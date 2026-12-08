#!/usr/bin/env python3
"""Parallel OpenCode research-agent runner for Phase 10 (Operation Prime-Supply Escape).

Runs `opencode run --standalone --auto -m <model> <prompt>` with stdin=DEVNULL,
prioritizes `opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free`,
guarantees disjoint output paths, and logs full timing, exit code, and errors to JSON.

Usage:
  python research/phase10/computational/run_opencode_phase10.py --manifest <manifest.json> --log <log.json> --workers 4
"""
import argparse
import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

SUBQ_MODEL = "opencode/subq-savant-1.4-free"
TINSEL_MODEL = "opencode/tinsel-alpha-free"
REQUIRED_MODELS = {SUBQ_MODEL, TINSEL_MODEL}


def run_job(job: dict) -> dict:
    task_id = job["task_id"]
    model = job["model"]
    if model not in REQUIRED_MODELS and not job.get("allow_other_opencode", False):
        raise ValueError(f"Disallowed model {model!r}; only {sorted(REQUIRED_MODELS)} permitted.")
    prompt = job["prompt"]
    out_path = Path(job["out_path"])
    timeout = job.get("timeout", 480)
    cwd = job.get("cwd", ".")
    files = job.get("files", [])
    worktree = job.get("worktree")

    out_path.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    t0_iso = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t0))
    cmd = ["opencode", "run", "--standalone", "--auto", "-m", model]
    if worktree:
        cmd.extend(["--worktree", str(worktree)])
    for f in files:
        cmd.extend(["-f", f])
    cmd.append(prompt)

    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        dt = round(time.time() - t0, 2)
        stdout = proc.stdout or ""
        stderr = proc.stderr or ""
        out_path.write_text(stdout, encoding="utf-8")
        combined_err = (stderr + "\n" + stdout).lower()
        usage_limit = (
            ("usage limit" in combined_err)
            or ("rate limit" in combined_err)
            or ("quota" in combined_err)
            or ("429" in combined_err)
        )
        return {
            "task_id": task_id,
            "role": job.get("role", ""),
            "programme": job.get("programme", ""),
            "model": model,
            "worktree": worktree or "",
            "started_utc": t0_iso,
            "duration_s": dt,
            "returncode": proc.returncode,
            "out_path": str(out_path),
            "stdout_chars": len(stdout),
            "stderr_snippet": stderr.strip()[:500],
            "stdout_snippet": stdout.strip()[:500],
            "usage_limit_hit": usage_limit,
            "status": "OK" if proc.returncode == 0 and len(stdout.strip()) > 0 else "ERROR",
            "independently_checked": False,
        }
    except subprocess.TimeoutExpired as exc:
        dt = round(time.time() - t0, 2)
        partial = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
        if partial:
            out_path.write_text(partial, encoding="utf-8")
        return {
            "task_id": task_id,
            "role": job.get("role", ""),
            "programme": job.get("programme", ""),
            "model": model,
            "worktree": worktree or "",
            "started_utc": t0_iso,
            "duration_s": dt,
            "returncode": -1,
            "out_path": str(out_path),
            "stdout_chars": len(partial),
            "stderr_snippet": f"Timeout after {timeout}s",
            "stdout_snippet": partial.strip()[:500],
            "usage_limit_hit": False,
            "status": "TIMEOUT",
            "independently_checked": False,
        }
    except Exception as exc:
        dt = round(time.time() - t0, 2)
        return {
            "task_id": task_id,
            "role": job.get("role", ""),
            "programme": job.get("programme", ""),
            "model": model,
            "worktree": worktree or "",
            "started_utc": t0_iso,
            "duration_s": dt,
            "returncode": -2,
            "out_path": str(out_path),
            "stdout_chars": 0,
            "stderr_snippet": str(exc)[:500],
            "stdout_snippet": "",
            "usage_limit_hit": False,
            "status": "EXCEPTION",
            "independently_checked": False,
        }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", required=True, help="Path to JSON list of jobs")
    parser.add_argument("--log", required=True, help="Path to JSON execution log")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()

    jobs = json.loads(Path(args.manifest).read_text(encoding="utf-8"))
    out_paths = [j["out_path"] for j in jobs]
    if len(out_paths) != len(set(out_paths)):
        raise ValueError("Duplicate out_path detected in manifest; agents must not overwrite each other.")

    results = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        for res in ex.map(run_job, jobs):
            results.append(res)
            print(
                f"[{res['status']}] {res['task_id']} ({res['model']}) "
                f"rc={res['returncode']} dt={res['duration_s']}s chars={res['stdout_chars']} "
                f"limit={res['usage_limit_hit']}",
                flush=True,
            )

    log_path = Path(args.log)
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
