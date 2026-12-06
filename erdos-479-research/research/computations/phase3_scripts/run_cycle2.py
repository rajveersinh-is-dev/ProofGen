#!/usr/bin/env python3
"""Run Phase 3 Cycle 2 OpenCode specialists (--standalone --auto, max_workers=2)."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase3"

CTX = (
    "Do NOT invoke any tools (no bash/python/read/glob/grep). Respond concisely (under 80 lines) with complete mathematical rigor.\n"
    "Target: Erdos Problem 479, A(k) = {n >= 1 : n | 2^n - k} for integer k != 1.\n"
    "Cycle 1 results to audit & extend:\n"
    "- Candidate Theorem A (Aurifeuillean 2^{2^s}): for all s >= 0, n = 2^s * p * q (p|L_l, q|R_l, ord_p(2)=ord_q(2)=4l, l>=7 prime) lies in A(2^{2^s}) with omega_o = 2.\n"
    "- Candidate Theorem B (Exact prime-power condition): for odd prime p, e >= 1, M >= 1, k in Z: p^e | 2^{M*p^e} - k <-> (p | 2^M - k) AND (p^e | k^{p-1} - 1).\n"
    "- Candidate Theorem C (Order-Aligned Outside-Support Barrier): for k not in {0,-1} union {2^i : i>=0}, finite S, {n = M*Q in A(k) : primeFactors(M) subseteq S union {2}, Q odd, gcd(M,Q)=1, forall p|Q, ord_p(2) | Q - 1} is FINITE!\n"
    "Label every claim [PROVED], [CONJECTURED], [HEURISTIC], [REFUTED], or [OPEN/OBSTRUCTED].\n"
)

TASKS = [
    (
        "cycle2_adversarial_audit_ABC.md",
        "opencode/tinsel-alpha-free",
        CTX + "\nROLE: Adversarial Mathematician.\n"
        "Try to BREAK Candidate Theorems A, B, and C!\n"
        "- For Theorem A: check s = 0, 1, 2, 100; check whether 2^s | 2^{2^s*p*q} - 2^{2^s} ALWAYS holds and whether p, q could collide with 2 or 5.\n"
        "- For Theorem B: check EVERY step of p^e | 2^{M*p^e} - k <-> p | 2^M - k AND p^e | k^{p-1} - 1 for odd prime p! Test p | k, k = 0, k = 1, k = -1, e = 1, e >= 2, and compare against false LTE claims (like v_p(2^{M p^e}-k) = v_p(2^M-k)+e, which is FALSE!).\n"
        "- For Theorem C: check edge cases Q = 1, 2 not in S, k = -2^i, and whether 'ord_p(2) | Q - 1' can be weakened to 'there exists ONE p | Q with ord_p(2) | Q - 1' (yielding an inductive peel-off lemma!). Report PASS or exact counterexample."
    ),
    (
        "cycle2_trackA_nonaligned_r2.md",
        "opencode/iceman-free",
        CTX + "\nROLE: Two-Prime & Higher-Support Specialist (Track A2/A3).\n"
        "1. Verify whether Candidate Theorem C extends to a peel-off lemma: if ONE prime p | Q satisfies ord_p(2) | Q - 1, then p | 2^M - k forces p into a bounded finite set!\n"
        "2. Now analyze the truly NON-ALIGNED case n = M * p^b * q^c in A(k) (k in K_remaining) where ord_p(2) !| q^c - 1 AND ord_q(2) !| p^b - 1.\n"
        "   - Can A_{=2}(2^i) with omega_o(i) >= 2 (e.g. k = 2^{15}) or A_{=2}(-2^i) be resolved, or why does equal-order Aurifeuillean fail when i != 2^s?\n"
        "   - What exact algebraic/analytic barrier prevents resolving A_{=2}(k) for generic k (either finiteness or infinitude)?"
    ),
    (
        "cycle2_trackB_unbounded_chains.md",
        "opencode/seaglass-alpha-free",
        CTX + "\nROLE: Multi-Prime Construction Specialist (Track B3/B4).\n"
        "Using Candidate Theorem B and exact criterion k^Q == k (mod n) <-> Q == 1 (mod ord_{odd(n)}(k)) (for n in A(k)):\n"
        "1. Analyze whether an infinite chain n_0 -> n_1 -> n_2 -> ... via composite multipliers Q_t = prod p_{t,j} (with |P_t| >= 2 allowed to grow!) can bypass the single-prime and Carmichael barriers.\n"
        "2. Specifically: given n in A(k), we need Q > 1 coprime to n with Q == 1 (mod ord_{odd(n)}(k)) AND for all p | Q, p | 2^{n*(Q/p)} - k. Can you choose P = {p_1, ..., p_r} first (e.g. primes dividing 2^{n*T} - k or cyclotomic blocks) to satisfy Q == 1 (mod ord_{odd(n)}(k))? Pinpoint the EXACT self-referential obstacle when Q/p != T."
    ),
    (
        "cycle2_trackD_sharp_reductions.md",
        "opencode/flint-40b-free",
        CTX + "\nROLE: Algebraic & Analytic Number Theorist (Track D & E).\n"
        "1. Formulate 2 genuinely WEAK, NON-CIRCULAR conjectures (no fake 'ord_p(2)=2^n' restrictions!) in prime-distribution / multiplicative-order theory that imply Erdos 479 for all k in K_remaining, and prove the exact implication cleanly.\n"
        "2. Check known literature results (Erdos-Odlyzko 1979 on divisors of 2^n-1, Stewart 1977/2013, Kobayashi, Kurlberg-Pomerance, Schinzel): explain accurately which part of A(k) they control and the exact missing bridge to A(k) infinite for k = 3, 5, 6."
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
                timeout=220,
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
