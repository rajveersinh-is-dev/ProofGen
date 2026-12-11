#!/usr/bin/env python3
"""Run focused Phase 3 Cycle 1 OpenCode specialists (--standalone --auto, max_workers=2)."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase3"
os.makedirs(OUT_DIR, exist_ok=True)

CTX = (
    "Do NOT invoke any tools (no bash/python/read/glob/grep). Respond concisely (under 85 lines) with complete mathematical rigor.\n"
    "Target: Erdos Problem 479, A(k) = {n >= 1 : n | 2^n - k} for integer k != 1; omega_o(n) = #{p odd prime : p | n}.\n"
    "Verified Lean 4 baseline (ProofGen/Erdos479/*.lean):\n"
    "- erdos_479_known_infinite: k in {0, -1} union {2^i : i>=1} union {-2^i : i>=1}.\n"
    "- odd_prime_pow_dvd_k_pow_pred_sub_one: odd p, p^a | n in A(k) => p^a | k^(p-1)-1.\n"
    "- A_le_one_infinite_iff: A_{<=1}(k) infinite <-> k in {0,-1} union {2^(2^a)}.\n"
    "- A_two_omegaO_eq_two_infinite: Aurifeuillean 2^(2l)+1 = L_l * R_l (l>=7 prime) gives p|L_l, q|R_l with ord_p(2)=ord_q(2)=4l, p*q in A(2).\n"
    "- finite_mem_A_of_primeFactors_sdiff_card_le_one: k not in {0,-1} union {2^i : i>=0}, finite S => {n in A(k) : #(primeFactors(n)\\S) <= 1} finite.\n"
    "- adjoin_coprime_iff (n in A(k), gcd(n,Q)=1 => nQ in A(k) iff k^Q == k (mod n) & Q | 2^{nQ}-k) and adjoin_squarefree_finset_iff.\n"
    "- bypass_twelve_witness: 4*23*1823 in A(12) while forall p !| 4, 4p not in A(12).\n"
    "- ngai_lam_wong_step (k=-2, n-1 | 2^n+1) and alekseyev_map_mem_A (2<=c or r=0 => 2^r(2^n-1) in A(2^{2^r(c-1)})).\n"
    "Label every claim [PROVED], [CONJECTURED], [HEURISTIC], [REFUTED], or [OPEN/OBSTRUCTED].\n"
)

TASKS = [
    (
        "cycle1_trackA_two_prime_r_support.md",
        "opencode/iceman-free",
        CTX + "\nROLE: Two-Prime & Bounded-Support Specialist (Track A1, A2, A3).\n"
        "1. Verify with a complete proof whether n = 2^s * p * q (p, q Aurifeuillean primes with ord_p(2)=ord_q(2)=4l, l>=7 prime) proves A_{=2}(2^{2^s}) is INFINITE for EVERY s >= 1 (k=4, 16, 256...). Check every divisibility step (including s <= 2^s * p * q and 4l | p-1 | pq-1 | 2^s(pq-1)).\n"
        "2. For k = 2^i with omega_o(i) >= 2 (e.g. i=15) and k = -2^i (i>=1), state what is provable vs open for A_{=2}(k).\n"
        "3. Track A3 (r=2 outside S): For generic k not in {0,-1} union {2^i : i>=0} and finite S, analyze {n in A(k) : #(primeFactors(n)\\S) <= 2}. Prove M = prod_{p in S} p^{v_p(n)} <= M_max, derive the coupled system for p^b, q^c outside S, and explain cleanly why r=1 finiteness does NOT generalize unconditionally to r=2 (and check if any subcase like shared order or b>=2 is provably finite)."
    ),
    (
        "cycle1_trackB_multiprime_extension.md",
        "opencode/seaglass-alpha-free",
        CTX + "\nROLE: Multi-Prime Construction Specialist (Track B1, B2, B3).\n"
        "1. State and prove the exact iff equivalence for n*Q in A(k) when n in A(k), gcd(n,Q)=1, and Q = prod_{j=1}^r p_j^{e_j} (with e_j >= 2 allowed), separating k^Q == k (mod n), prime-level p_j | 2^{n*Q/p_j^{e_j}} - k, and p_j^{e_j}-valuation lifting.\n"
        "2. Dissect k^Q == k (mod n) when gcd(k, n) > 1 (e.g. n=2 in A(10), n=4 in A(12), n=20=4*5 in A(-4)): give the exact CRT criterion on Q (mod ord_{n'}(k)) where n = n_0 * n' splits primes dividing k vs coprime to k, explaining when k^Q == k (mod n) holds for ALL odd Q!\n"
        "3. Explain the exact algebraic/analytic obstruction blocking an unconditional repeatable multi-prime step (n, I) -> (n*Q, I') for generic k."
    ),
    (
        "cycle1_trackB4_reverse_engineering.md",
        "opencode/tinsel-alpha-free",
        CTX + "\nROLE: Multiplicative-Order & Reverse Construction Specialist (Track B4).\n"
        "Instead of extending a seed n, try designing prime factors p_1,...,p_r FIRST.\n"
        "1. Suppose n = 2^a * prod p_j with ord_{p_j}(2) = d_j. Derive the exact compatibility condition for n in A(k), and contrast k=1 (AGP Carmichael: all target residues = 1 mod d_j) vs k != 1 (target residues ind_2(k) mod d_j vary unpredictably with p_j).\n"
        "2. Test whether choosing primes p_j | 2^M - k (or cyclotomic/binomial divisors) can align discrete logs or self-consistently force prod p_j == M (mod lcm d_j). Prove precisely why naive CRT / fixed-L constructions fail or hit an open exponential-congruence obstruction."
    ),
    (
        "cycle1_trackC_recurrences_generalized.md",
        "opencode/flint-40b-free",
        CTX + "\nROLE: Recurrence & Invariant Specialist (Track C1, C2, C3).\n"
        "1. Test whether Ngai-Lam-Wong (n -> 2^n+2 preserving n-1 | 2^n+1 for k=-2) or ANY coupled divisor invariant (a_j n + b_j) | 2^{e_j n} - c_j can close under n -> alpha * 2^{beta n} + gamma for any k not in {0, -1, +-2^i}. Prove the exact algebraic collapse/obstruction.\n"
        "2. For Alekseyev's identity n in A(c) => 2^r(2^n-1) in A(2^{2^r(c-1)}), analyze all generalized shifts f(n) = A*(2^{B n} - C) or A*2^n + B mapping A(c) -> A(c'): prove which algebraic constraints force c' to be a power of 2 (or +/-1, 0), explaining why no new k is reached."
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
                timeout=150,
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
