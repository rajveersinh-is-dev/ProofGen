#!/usr/bin/env python3
"""Run focused Cycle 1 Track B and Track B4 OpenCode agents (--standalone --auto, max_workers=2, 240s)."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase3"

CTX = (
    "Do NOT invoke any tools (no bash/python/read/glob/grep). Respond concisely (under 75 lines) with complete mathematical rigor.\n"
    "Target: Erdos Problem 479, A(k) = {n >= 1 : n | 2^n - k} for k != 1.\n"
    "Baseline: adjoin_coprime_iff (gcd(n,Q)=1 => nQ in A(k) iff k^Q == k (mod n) & Q | 2^{nQ}-k), adjoin_squarefree_finset_iff, "
    "bypass_ten_witness (2*13*641 in A(10)), bypass_twelve_witness (4*23*1823 in A(12) while 4p not in A(12)).\n"
    "Label every claim [PROVED], [CONJECTURED], [HEURISTIC], [REFUTED], or [OPEN/OBSTRUCTED].\n"
)

TASKS = [
    (
        "cycle1_trackB_multiprime_extension.md",
        "opencode/nemotron-3.5-lightning-free",
        CTX + "\nROLE: Multi-Prime Construction Specialist (Track B1, B2, B3).\n"
        "1. State and prove the exact iff equivalence for n*Q in A(k) when n in A(k), gcd(n,Q)=1, Q = prod_{j=1}^r p_j^{e_j} (e_j >= 1):\n"
        "   Separate (i) k^Q == k (mod n), (ii) p_j | 2^{n*Q/p_j^{e_j}} - k, and (iii) p_j^{e_j}-valuation condition (and explain why e_j >= 2 faces p_j^{e_j} | k^{p_j-1}-1 Wieferich obstruction).\n"
        "2. Characterize k^Q == k (mod n) EXACTLY when gcd(k, n) > 1 (decompose n = n_0 * n_1 with primeFactors(n_0) subseteq primeFactors(k) and gcd(n_1, k) = 1; show when k^Q == k (mod n_0) is automatic for all odd Q, e.g. n=2 in A(10), n=4 in A(12), n=20 in A(-4)).\n"
        "3. Pinpoint the exact obstruction preventing an unconditional repeatable step (n, I) -> (n*Q, I') for generic k."
    ),
    (
        "cycle1_trackB4_reverse_engineering.md",
        "opencode/iceman-free",
        CTX + "\nROLE: Multiplicative-Order & Reverse Construction Specialist (Track B4).\n"
        "1. Test the Carmichael/order-aligned ansatz: suppose n = M * Q in A(k) with odd Q, gcd(M, Q)=1, primeFactors(M) subseteq S, and forall p | Q, ord_p(2) | Q - 1 (which includes equal orders ord_{p_j}(2)=d AND Q == 1 (mod lcm ord_{p_j}(2))). Prove rigorously that for k not in {0, -1} union {2^i : i >= 0}, there are only FINITELY MANY such n!\n"
        "2. Explain what this implies for Track B4 reverse engineering: any infinite family in A(k) for k in K_remaining MUST avoid Carmichael alignment Q == 1 (mod lcm ord_p(2)) and instead match nonzero discrete logs ind_2(k) mod ord_p(2).\n"
        "3. Evaluate whether choosing primes from 2^M - k or cyclotomic polynomials can overcome this for generic k, or state the exact remaining gap."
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
