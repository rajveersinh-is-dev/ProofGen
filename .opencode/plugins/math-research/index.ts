import { Plugin } from "@opencode/plugin"
import { spawn } from "node:child_process"

// math-research plugin: bounded-output Lean/Mathlib tools so agents
// can build/check/search without flooding context with raw logs.

const TAIL = 8000

function run(
  cwd: string,
  cmd: string,
  args: string[],
  timeoutMs: number,
  signal?: AbortSignal,
): Promise<{ code: number | null; out: string }> {
  return new Promise((resolve) => {
    const child = spawn(cmd, args, { cwd, shell: false })
    let out = ""
    const timer = setTimeout(() => child.kill("SIGKILL"), timeoutMs)
    const onAbort = () => child.kill("SIGKILL")
    signal?.addEventListener("abort", onAbort)
    child.stdout.on("data", (d) => (out += d.toString()))
    child.stderr.on("data", (d) => (out += d.toString()))
    child.on("error", (e) => {
      clearTimeout(timer)
      signal?.removeEventListener("abort", onAbort)
      resolve({ code: -1, out: `${out}\n[spawn error: ${e.message}]` })
    })
    child.on("close", (code) => {
      clearTimeout(timer)
      signal?.removeEventListener("abort", onAbort)
      resolve({ code, out })
    })
  })
}

function tail(s: string, n = TAIL): string {
  return s.length > n ? `[...truncated ${s.length - n} chars...]\n` + s.slice(-n) : s
}

export default Plugin.define({
  id: "math-research",
  async setup(ctx) {
    const cwd = ctx.location.directory
    await ctx.tool.transform((editor) => {
      editor.namespace({
        name: "math",
        description:
          "Lean/Mathlib research tools with bounded output: single-file checks, full lake builds, axiom audits, forbidden-marker scans, Mathlib search.",
      })

      editor.add({
        name: "lean_check",
        description:
          "Type-check one Lean file with `lake env lean <path>` from the repo root. Returns exit code plus the tail of output. Does NOT replace the final full `lake build`.",
        input: {
          type: "object",
          properties: {
            path: { type: "string", description: "Path to the .lean file, relative to repo root" },
          },
          required: ["path"],
          additionalProperties: false,
        },
        options: { namespace: "math", codemode: false },
        execute: async (input: { path: string }, context) => {
          const { code, out } = await run(cwd, "lake", ["env", "lean", input.path], 1800000, context.signal)
          return { content: `lake env lean ${input.path}\nexit=${code}\n${tail(out)}` }
        },
      })

      editor.add({
        name: "lake_build",
        description:
          "Run the full project build `lake build`. Returns exit code and output tail. Long-running; use only as the final verification gate after the last edit.",
        input: { type: "object", properties: {}, additionalProperties: false },
        options: { namespace: "math", codemode: false },
        execute: async (_input: Record<string, never>, context) => {
          const { code, out } = await run(cwd, "lake", ["build"], 3600000, context.signal)
          const sorryWarnings = (out.match(/declaration uses 'sorry'/g) ?? []).length
          return { content: `lake build\nexit=${code}\nsorry_warnings=${sorryWarnings}\n${tail(out)}` }
        },
      })

      editor.add({
        name: "axiom_audit",
        description:
          "Run the project's axiom audit (erdos-479-research/formal/AxiomAudit.lean). Returns declaration count, non-standard-axiom count (only propext, Classical.choice, Quot.sound permitted), and output tail.",
        input: { type: "object", properties: {}, additionalProperties: false },
        options: { namespace: "math", codemode: false },
        execute: async (_input: Record<string, never>, context) => {
          const { code, out } = await run(
            cwd,
            "lake",
            ["env", "lean", "erdos-479-research/formal/AxiomAudit.lean"],
            1800000,
            context.signal,
          )
          const lists = [...out.matchAll(/depends on axioms: \[([^\]]*)\]/gs)].map((m) => m[1])
          const allowed = new Set(["propext", "Classical.choice", "Quot.sound"])
          const nonstandard = lists.filter((body) =>
            body
              .replace(/\s+/g, " ")
              .split(",")
              .map((t) => t.trim())
              .filter(Boolean)
              .some((t) => !allowed.has(t)),
          )
          const declLines = lists
          return {
            content:
              `axiom audit\nexit=${code}\ndeclarations=${declLines.length}\nnonstandard=${nonstandard.length}\n` +
              (nonstandard.length ? `NON-STANDARD:\n${nonstandard.slice(0, 20).join("\n")}\n` : "") +
              tail(out),
          }
        },
      })

      editor.add({
        name: "marker_scan",
        description:
          "Scan Lean sources for forbidden markers (sorry/admit/axiom escapes/native_decide/ofReduceBool/trustCompiler). Optional path restricts to one file/dir; default scans ProofGen/. Judge hits: comments mentioning markers are not violations, code hits are.",
        input: {
          type: "object",
          properties: {
            path: { type: "string", description: "Optional file or directory to scan (default ProofGen)" },
          },
          required: [],
          additionalProperties: false,
        },
        options: { namespace: "math", codemode: false },
        execute: async (input: { path?: string }, context) => {
          const target = input.path ?? "ProofGen"
          const pattern =
            "sorry|admit|Admitted|oops|cheat|sorryAx|native_decide|ofReduceBool|trustCompiler|believe_me"
          let r = await run(cwd, "rg", ["-n", "-S", "--glob", "*.lean", "--max-count", "5", pattern, target], 120000, context.signal)
          if (r.code === -1 || r.out.includes("[spawn error")) {
            r = await run(cwd, "grep", ["-rn", "-E", "--include=*.lean", pattern, target], 120000, context.signal)
          }
          const lines = r.out.split("\n").filter((l) => l.trim().length > 0)
          return { content: `marker_scan ${target} (rg exit=${r.code})\nhits=${lines.length}\n${lines.slice(0, 100).join("\n")}` }
        },
      })

      editor.add({
        name: "search_mathlib",
        description:
          "Search the vendored Mathlib source (.lake/packages/mathlib/Mathlib) for a regex pattern. Returns up to 60 matching lines with file:line. Falls back to grep if ripgrep is unavailable.",
        input: {
          type: "object",
          properties: {
            pattern: { type: "string", description: "Regex pattern to search for" },
          },
          required: ["pattern"],
          additionalProperties: false,
        },
        options: { namespace: "math", codemode: false },
        execute: async (input: { pattern: string }, context) => {
          const dir = ".lake/packages/mathlib/Mathlib"
          let r = await run(cwd, "rg", ["-n", "-g", "*.lean", "--max-count", "3", input.pattern, dir], 120000, context.signal)
          if (r.code === -1 || r.out.includes("[spawn error")) {
            r = await run(cwd, "grep", ["-rn", "-E", "--include=*.lean", input.pattern, dir], 120000, context.signal)
          }
          const lines = r.out.split("\n").filter((l) => l.trim().length > 0)
          return { content: `search_mathlib /${input.pattern}/\nlines=${lines.length} (showing 60)\n${lines.slice(0, 60).join("\n")}` }
        },
      })
    })
  },
})
