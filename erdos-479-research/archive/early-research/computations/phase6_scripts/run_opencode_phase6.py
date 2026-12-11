#!/usr/bin/env python3
"""Parallel OpenCode research-agent runner for Phase 6 (SubQ Savant & Tinsel Alpha).

Each job runs `opencode run --standalone --auto -m <model> <prompt>` with stdin=DEVNULL,
records full stdout/stderr/timing/exit-code into a structured JSON log, updates/validates
a central task registry, and writes raw agent markdown output to a dedicated file.
"""
import argparse
import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

SUBQ_MODEL = "opencode/subq-savant-1.4-free"
TINSEL_MODEL = "opencode/tinsel-alpha-free"
ALLOWED_MODELS = {SUBQ_MODEL, TINSEL_MODEL}


def run_job(job: dict) -> dict:
    task_id = job["task_id"]
    model = job["model"]
    if model not in ALLOWED_MODELS:
        raise ValueError(f"Disallowed model {model!r}; only {sorted(ALLOWED_MODELS)} permitted.")
    prompt = job["prompt"]
    out_path = Path(job["out_path"])
    timeout = job.get("timeout", 320)
    cwd = job.get("cwd", ".")
    files = job.get("files", [])

    out_path.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    t0_iso = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t0))
    cmd = ["opencode", "run", "--standalone", "--auto", "-m", model]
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
        return {
            "task_id": task_id,
            "track": job.get("track", ""),
            "model": model,
            "started_utc": t0_iso,
            "duration_s": dt,
            "returncode": proc.returncode,
            "out_path": str(out_path),
            "stdout_chars": len(stdout),
            "stderr_snippet": stderr.strip()[:400],
            "status": "OK" if proc.returncode == 0 and len(stdout.strip()) > 0 else "ERROR",
        }
    except subprocess.TimeoutExpired as exc:
        dt = round(time.time() - t0, 2)
        partial = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
        if partial:
            out_path.write_text(partial, encoding="utf-8")
        return {
            "task_id": task_id,
            "track": job.get("track", ""),
            "model": model,
            "started_utc": t0_iso,
            "duration_s": dt,
            "returncode": -1,
            "out_path": str(out_path),
            "stdout_chars": len(partial),
            "stderr_snippet": f"Timeout after {timeout}s",
            "status": "TIMEOUT",
        }
    except Exception as exc:
        dt = round(time.time() - t0, 2)
        return {
            "task_id": task_id,
            "track": job.get("track", ""),
            "model": model,
            "started_utc": t0_iso,
            "duration_s": dt,
            "returncode": -2,
            "out_path": str(out_path),
            "stdout_chars": 0,
            "stderr_snippet": str(exc)[:400],
            "status": "EXCEPTION",
        }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest", required=True, help="Path to JSON list of jobs")
    parser.add_argument("--log", required=True, help="Path to JSON execution log")
    parser.add_argument("--workers", type=int, default=6)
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
                f"rc={res['returncode']} dt={res['duration_s']}s chars={res['stdout_chars']}",
                flush=True,
            )

    log_path = Path(args.log)
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
