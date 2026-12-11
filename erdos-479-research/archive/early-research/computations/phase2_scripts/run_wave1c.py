#!/usr/bin/env python3
"""Run remaining 5 OpenCode models with --standalone --auto (max_workers=2) cleanly."""
import concurrent.futures
import os
import subprocess
import time

from run_wave1b import TASKS

OUT_DIR = "erdos-479-research/agent_outputs/phase2"

def run_agent(item):
    fname, model, prompt = item
    if fname == "wave1b_agent5_independent_constructions.md":
        return fname, model, 0, 0.0, os.path.getsize(os.path.join(OUT_DIR, fname))
    # Replace header instruction to emphasize zero tools and --standalone friendliness
    prompt_clean = "Do NOT use any tools (no read/glob/grep/bash/python). Answer purely with mathematical rigor.\n\n" + prompt
    t0 = time.time()
    out_path = os.path.join(OUT_DIR, fname)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(f"# {fname}\nModel: `{model}`\n\n")
        f.flush()
        try:
            r = subprocess.run(
                ["opencode", "run", "--standalone", "--auto", "-m", model, prompt_clean],
                stdin=subprocess.DEVNULL,
                stdout=f,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=180,
            )
            dt = time.time() - t0
            rc = r.returncode
        except Exception as e:
            dt = time.time() - t0
            f.write(f"\n\n[ERROR/TIMEOUT after {dt:.1f}s]: {e}\n")
            rc = -1
    size = os.path.getsize(out_path)
    return fname, model, rc, round(dt, 1), size

def main():
    todo = [t for t in TASKS if t[0] != "wave1b_agent5_independent_constructions.md"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        for res in ex.map(run_agent, todo):
            print(res, flush=True)

if __name__ == "__main__":
    main()
