"""Spawn exactly FIVE parallel OpenCode subagents for a Project A109905 wave.

Mandatory configuration:
- Framework: OpenCode CLI only
- Provider: subquadratic (Subquadratic)
- Model: passed explicitly via --model (default: subquadratic/subq-savant-1.4)
- Parallelism: strictly 5 concurrent subprocesses
- Zero silent fallback to other providers or models.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
WAVES_DIR = ROOT / "findings" / "a109905" / "waves"


def run_agent(
    agent_idx: int,
    wave_dir: Path,
    model: str,
    timeout_s: int,
    use_standalone: bool,
) -> dict:
    prompt_path = wave_dir / f"PROMPT_{agent_idx}.md"
    out_path = wave_dir / f"AGENT{agent_idx}.md"
    log_path = wave_dir / f"AGENT{agent_idx}.log"
    if not prompt_path.exists():
        raise FileNotFoundError(f"Missing prompt file: {prompt_path}")

    prompt_text = prompt_path.read_text(encoding="utf-8")
    cmd = [
        "opencode",
        "run",
        "--model",
        model,
        "--auto",
        "--archived",
        "--title",
        f"A109905-{wave_dir.name}-Agent{agent_idx}",
    ]
    if use_standalone:
        cmd.append("--standalone")
    cmd.append(prompt_text)

    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(ROOT),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
        elapsed = round(time.monotonic() - t0, 2)
        log_path.write_text(
            f"CMD: {' '.join(cmd[:-1])} <prompt:{len(prompt_text)} chars>\n"
            f"EXIT: {proc.returncode}\n"
            f"ELAPSED_S: {elapsed}\n"
            f"--- STDOUT ---\n{proc.stdout}\n"
            f"--- STDERR ---\n{proc.stderr}\n",
            encoding="utf-8",
        )
        return {
            "agent": agent_idx,
            "exit_code": proc.returncode,
            "elapsed_s": elapsed,
            "deliverable_exists": out_path.exists(),
            "deliverable_bytes": out_path.stat().st_size if out_path.exists() else 0,
            "stdout_tail": proc.stdout[-400:],
            "stderr_tail": proc.stderr[-400:],
        }
    except subprocess.TimeoutExpired as exc:
        elapsed = round(time.monotonic() - t0, 2)
        log_path.write_text(
            f"TIMEOUT after {elapsed}s (limit {timeout_s}s)\n"
            f"--- STDOUT ---\n{exc.stdout or ''}\n"
            f"--- STDERR ---\n{exc.stderr or ''}\n",
            encoding="utf-8",
        )
        return {
            "agent": agent_idx,
            "exit_code": -1,
            "elapsed_s": elapsed,
            "timeout": True,
            "deliverable_exists": out_path.exists(),
            "deliverable_bytes": out_path.stat().st_size if out_path.exists() else 0,
        }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--wave", type=int, required=True, help="Wave number (e.g. 1)")
    parser.add_argument(
        "--model",
        type=str,
        default="subquadratic/subq-savant-1.4",
        help="Exact OpenCode provider/model[#variant]",
    )
    parser.add_argument("--timeout", type=int, default=900, help="Per-agent timeout (seconds)")
    parser.add_argument("--standalone", action="store_true", help="Pass --standalone")
    args = parser.parse_args()

    if not args.model.startswith("subquadratic/"):
        print(
            f"REFUSED: model {args.model!r} is not under provider 'subquadratic/'",
            file=sys.stderr,
        )
        return 2

    wave_dir = WAVES_DIR / f"WAVE_{args.wave:03d}"
    if not wave_dir.is_dir():
        print(f"Missing wave directory: {wave_dir}", file=sys.stderr)
        return 2

    for i in range(1, 6):
        if not (wave_dir / f"PROMPT_{i}.md").exists():
            print(f"Missing {wave_dir / f'PROMPT_{i}.md'}", file=sys.stderr)
            return 2

    t0 = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
        futures = [
            ex.submit(run_agent, i, wave_dir, args.model, args.timeout, args.standalone)
            for i in range(1, 6)
        ]
        results = sorted([f.result() for f in futures], key=lambda r: r["agent"])

    summary = {
        "wave": args.wave,
        "model": args.model,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": results,
    }
    (wave_dir / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0 if all(r["exit_code"] == 0 and r["deliverable_exists"] for r in results) else 1


if __name__ == "__main__":
    sys.exit(main())
