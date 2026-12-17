#!/usr/bin/env python3
"""Probe installed OpenCode models for Phase 4 availability and quota status."""
import concurrent.futures
import subprocess
import time

MODELS = [
    "opencode/subq-savant-1.4-free",
    "opencode/flint-40b-free",
    "opencode/iceman-free",
    "opencode/nemotron-3.5-lightning-free",
    "opencode/seaglass-alpha-free",
    "opencode/tinsel-alpha-free",
    "opencode/big-pickle",
    "opencode/deepseek-v4.1-flash-free",
    "opencode/hy4-flash-free",
    "opencode/mimo-v2.6-flash-free",
    "opencode/nemotron-3.5-super-vl-free",
    "opencode/tidepool-alpha-free",
]

PROMPT = "Reply with exactly: OK_PHASE4 and nothing else. Do not call any tools."

def probe(model):
    t0 = time.time()
    try:
        r = subprocess.run(
            ["opencode", "run", "--auto", "-m", model, PROMPT],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
        dt = round(time.time() - t0, 1)
        out = (r.stdout + "\n" + r.stderr).strip().replace("\n", " | ")[:160]
        return model, r.returncode, dt, out
    except Exception as e:
        return model, -1, round(time.time() - t0, 1), str(e)[:160]

if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
        for res in ex.map(probe, MODELS):
            print(res, flush=True)
