#!/usr/bin/env python3
"""Run Phase 3 Cycle 3 OpenCode deep escalation (--standalone --auto, max_workers=2)."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase3"

CTX = (
    "Do NOT invoke any tools (no bash/python/read/glob/grep). Respond concisely (under 80 lines) with complete mathematical rigor.\n"
    "Target: Erdos Problem 479, A(k) = {n >= 1 : n | 2^n - k} for k != 1.\n"
    "Already proved in Phase 1-3:\n"
    "- A(k) infinite for k in {0,-1} union {2^i : i>=1} union {-2^i : i>=1}.\n"
    "- A_{=2}(2^{2^s}) infinite for all s >= 0 (Aurifeuillean 2^s*p*q).\n"
    "- Exact prime-power iff: p^e | 2^{M*p^e}-k <-> (p | 2^M - k) AND (p^e | k^{p-1} - 1) (odd p, e>=1).\n"
    "- Order-aligned outside-support barrier: for k not in {0,-1} union {2^i}, finite S, only finitely many n=MQ in A(k) have all p|Q satisfying ord_p(2) | Q-1 (kills Carmichael Q==1 mod L and equal-order p_j).\n"
    "Label every claim [PROVED], [CONJECTURED], [HEURISTIC], [REFUTED], or [OPEN/OBSTRUCTED].\n"
)

TASKS = [
    (
        "cycle3_one_k_breakthrough_attempt.md",
        "opencode/iceman-free",
        CTX + "\nROLE: Chief Structural Number Theorist (Breakthrough Attempt on ANY Single k in K_remaining).\n"
        "Ask: Can ANY single integer k in K_remaining = Z \\ ({0,-1,1} union {+-2^i : i>=1}) (for example k=3, -3, 5, 6, 10, 12, or a custom crafted k = 2^a +- 2^b or k = c*2^i) admit an unconditional infinite family in A(k)?\n"
        "Test every conceivable mechanism:\n"
        "1. Algebraic factorization of 2^n - k (e.g., k = 2^a + 2^b = 2^b(2^{a-b}+1), or k = 2^a - 2^b, or k = c^2 * 2^a, or Aurifeuillean-like k = +-4*m^4, or Cunningham 2^{4m} + 4 = (2^{2m}-2^{m+1}+2)(2^{2m}+2^{m+1}+2))!\n"
        "2. WAIT: Check k = -4? No, -4 is -2^2. What about k = +-2^{something} * m? Can ANY polynomial/cyclotomic/Sophie-Germain identity force n | 2^n - k infinitely often for ANY k not in {0, -1, +-2^i}?\n"
        "Prove either a positive construction for a new k OR an exact structural obstruction explaining why every algebraic factorization of 2^n - k requires k in {0, -1, +-2^i}!"
    ),
    (
        "cycle3_trackD_weakest_conjectures.md",
        "opencode/nemotron-3.5-lightning-free",
        CTX + "\nROLE: Analytic & Order-Theoretic Specialist (Track D — Weakest Closing Conjectures).\n"
        "1. Formulate 2 genuinely WEAK, NON-CIRCULAR conjectures in prime-distribution / multiplicative-order theory (e.g. a shifted-exponential equidistribution or Artin-type simultaneous order+discrete-log density conjecture for 2^n - k) that rigorously imply A(k) is infinite for every k in K_remaining.\n"
        "   Check carefully: do NOT impose impossible conditions like ord_p(2) = 2^n (Fermat primes!) or p | 2^M - k with fixed M.\n"
        "   Prove the implication Conjecture => A(k).Infinite cleanly, step by step.\n"
        "2. Check precisely how much is known unconditionally (Stewart's theorem on P^+(2^n - k), Baker-Wustholz, Schinzel, Erdős-Odlyzko / Kurlberg-Pomerance) and identify the exact missing bridge."
    ),
]

def run_agent(item):
    fname, model, prompt = item
    t0 = time.time()
    out_path = os.path.join(OUT_DIR, fname)
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(f"# {fname}\nModel: `{model}`\n\n")
        f.flush()
        try:
            r = subprocess.run(
                ["opencode", "run", "--standalone", "--auto", "-m", model, prompt],
                stdin=subprocess.DEVNULL,
                stdout=f,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=240,
            )
            dt = time.time() - t0
            rc = r.returncode
        except Exception as e:
            dt = time.time() - t0
            f.write(f"\n\n[ERROR/TIMEOUT after {dt:.1f}s]: {e}\n")
            rc = -1
    return fname, model, rc, round(dt, 1), os.path.getsize(out_path)

if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        for res in ex.map(run_agent, TASKS):
            print(res, flush=True)
