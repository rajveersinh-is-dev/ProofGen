#!/usr/bin/env python3
"""Run Phase 2 Wave 1 OpenCode agents in parallel across 6 distinct models."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase2"
os.makedirs(OUT_DIR, exist_ok=True)

SHARED_CONTEXT = (
    "CRITICAL DEFINITION — Erdős Problem 479:\n"
    "For integer k != 1, define A(k) = { n in Z_{>0} : n | 2^n - k }.\n"
    "Let omega_o(n) = #{ p : p odd prime, p | n }, and A_{<=r}(k) = { n in A(k) : omega_o(n) <= r }.\n"
    "Already PROVED & FORMALIZED in ProofGen/Erdos479/*.lean (do NOT modify any repository files!):\n"
    "- A(k) is infinite for k in {0, -1} union {2^i : i >= 1} union {-2^i : i >= 1}.\n"
    "- For all k != 1, exists n > 1 in A(k) (k=3 witness: 4700063497 = 19 * 47 * 5263229).\n"
    "- If n in A(k): k odd => n odd; 2^a | n => 2^a | k; odd p | k => p !| n.\n"
    "- Global Euler valuation bound: odd prime p, p^a | n in A(k) => p^a | k^(p-1) - 1.\n"
    "- Hence for k not in {-1, 0, 1}, any finite prime set S supports finitely many n in A(k).\n"
    "- For k not in {2^i : i >= 0}, any fixed M >= 1 admits finitely many primes p with M*p in A(k).\n"
    "- Prime-adjoining lemma: n in A(k), p prime, p !| n, p | 2^n - k, k^p == k (mod n) => n*p in A(k).\n"
    "RULES: Do NOT edit repo files. Do NOT waste turns browsing huge docs; all needed definitions are above. "
    "Use fast inline Python (`python -c ...`) ONLY to test edge cases or verify claims. "
    "Be brutally honest: clearly separate PROVED, CONJECTURED, REFUTED, and OPEN/OBSTRUCTED."
)

TASKS = [
    (
        "wave1_agent2_bounded_support.md",
        "opencode/subq-savant-1.4-free",
        SHARED_CONTEXT + "\n\nROLE: Agent 2 — Bounded Odd-Prime Support Researcher (Track A1 & A2).\n"
        "1. Completely classify WHICH integers k != 1 have A_{<=1}(k) infinite vs finite! "
        "Explicitly analyze: (a) b = 0 (n = 2^a); (b) k = 0; (c) k = -1 (show {n in A(-1) : omega_o(n)<=1} = {3^b : b>=0}); "
        "(d) k = 2^{2^a} (a >= 0: prove 2^a * p in A(2^{2^a}) for all odd primes p!); (e) k = 2^i != 2^{2^a} (e.g. k=8); "
        "(f) k = -2^i (i>=1); (g) general k. Give complete, gap-free proofs for BOTH directions.\n"
        "2. Analyze A_{<=2}(k) (n = 2^a * p^b * q^c, p < q odd primes, b,c >= 1): "
        "Prove A_{<=2}(-1) is infinite (e.g. 3^m * 19 in A(-1) for m>=2), A_{<=2}(2^{2^a}) is infinite, and A_{<=2}(2^{2^s * p^e}) is infinite. "
        "Even check whether A_{=2}(2) is infinite (e.g. Aurifeuillean pairs p*q | Phi_{4*l}(2))! "
        "For k not in {0, -1} union {2^i : i>=1}, prove finiteness whenever min(p,q) <= X, derive the coupled system when p,q -> infinity, and isolate exact Wieferich/coupled-congruence obstructions."
    ),
    (
        "wave1_agent1_6_structural_orders.md",
        "opencode/iceman-free",
        SHARED_CONTEXT + "\n\nROLE: Agent 1 & 6 — Structural Number Theorist & Order Specialist (Track A3).\n"
        "1. Test and prove the sharp generalization: Finite-Support-Plus-One-Prime-Power Theorem! "
        "Specifically, for k not in {0, -1} union {2^i : i >= 0} (check k=1 too!) and any finite set of primes S, is { n in A(k) : #(n.primeFactors \\ S) <= 1 } ALWAYS finite (allowing arbitrary prime power q^c outside S)? Give an exact proof and check every boundary case (k=0, -1, 1, 2^i, -2^i, q=2, c=0)!\n"
        "2. Deduce: for k not in {0, -1} union {2^i : i >= 1}, any infinite subset of A(k) must satisfy BOTH P^+(n) -> infinity AND P_2^+(n) -> infinity (second-largest prime factor tends to infinity)!\n"
        "3. Refine p^a | k^(p-1) - 1 via ord_{p^a}(2), ord_p(k), and Carmichaels lambda(n), and analyze omega_o(n) <= r (r >= 2)."
    ),
    (
        "wave1_agent3_multiprime_growth.md",
        "opencode/seaglass-alpha-free",
        SHARED_CONTEXT + "\n\nROLE: Agent 3 — Multi-Prime Construction Researcher (Track B).\n"
        "1. Derive EXACT iff conditions for n*Q in A(k) given n in A(k) and gcd(n, Q) = 1, for squarefree Q = p_1...p_r and general Q = prod p_j^{e_j}.\n"
        "2. Can simultaneous multi-prime adjoining (e.g. Q = p_1*p_2 where k^{p_j} != k (mod n) individually, yet k^{p_1*p_2} == k (mod n)) overcome the single-prime bottleneck? Test computationally (recall 2 -> 16666 = 2*13*641 for k=10 and 2 -> 946 = 2*11*43 for k=-2!), formalize the exact sufficiency conditions for k^Q == k (mod n) and prod_j compatibility, and honestly evaluate why guaranteeing the p_j simultaneously still hits or avoids prime-distribution obstacles.\n"
        "3. Analyze repeatability invariants I(k, n) preserved under n -> n*Q."
    ),
    (
        "wave1_agent4_generalized_recurrences.md",
        "opencode/flint-40b-free",
        SHARED_CONTEXT + "\n\nROLE: Agent 4 — Recursive Invariant & Generalizing Special Cases Researcher (Track C).\n"
        "Compare the mechanisms of k=0 (2^m), k=2 (odd p / 2^n-1), k=-1 (3^m), k=-2 (coupled n-1 | 2^n+1), k=2^i (n=ip + primes == 1 mod d), and k=-2^i (Bang lift n -> np via Phi_{2(n-i)}(2)).\n"
        "1. Systematically test whether ANY new family of integers k (such as k = 1 - 2^i, k = 2^i + 1, k = 2^a +- 2^b, k = c * 2^i for odd |c| >= 3, or parametric coupled invariants (a*n + b) | 2^n - d) yields an unconditional proof.\n"
        "2. Explain structurally WHY 2^n - k splitting as a power-scaled binomial 2^a (2^{n-a} +- 1) is needed by all 5 known proofs, and identify any potential generalized coupled recurrences or obstructions (check in Python up to 10^5)."
    ),
    (
        "wave1_agent5_independent_constructions.md",
        "opencode/nemotron-3.5-lightning-free",
        SHARED_CONTEXT + "\n\nROLE: Agent 5 — Independent Construction Researcher (Track D).\n"
        "Work completely independently of prime-adjoining! Investigate:\n"
        "1. Non-anchored squarefree CRT / Korselt constructions (n = prod p_j without requiring subsets in A(k)): exact compatibility conditions and discrete-log obstruction.\n"
        "2. Diophantine / Baker / Mahler / Zsigmondy bounds on P^+(2^n - k): what can Stewart / Shorey-Tijdeman establish vs why prime-factor growth doesn't give n | 2^n - k.\n"
        "3. Formulate the WEAKEST clean conditional assumptions (e.g. Artin-type, Hooley, prime divisors of 2^n - k in residue classes, GRH) that imply A(k) infinite for fixed generic k or all k != 1.\n"
        "4. Search for ANY genuinely different algebraic or Euclidean identity yielding infinite A(k) or A_2(k) (check Aurifeuillean 2^{2l}+1 for k=2, etc.)."
    ),
    (
        "wave1_agent10_adversarial.md",
        "opencode/tinsel-alpha-free",
        SHARED_CONTEXT + "\n\nROLE: Agent 10 — Adversarial Mathematician.\n"
        "Attack EVERY proposed Phase 2 lemma and search for counterexamples / subtle exceptions:\n"
        "1. Edge cases of A_{<=1}(k) infinite iff k in {0, -1} union {2^{2^a} : a >= 0}: check k=1, 0, -1, 2, 4, 8, 16, -2, -4, -8, -16, p=2, b=0, and negative powers.\n"
        "2. Disprove naive generalizations of finite support to omega_o <= 2: explicitly verify counterexamples k=-1 (3^m * 19, 3^m * 87211), k=8 (3*p), k=2^{2^s * p^e}, and check k=2 (2-prime Poulet / Aurifeuillean pairs).\n"
        "3. Stress-test the Finite-Support-Plus-One-Prime-Power hypothesis: verify whether ANY excluded case besides {0, -1} union {2^i : i >= 0} escapes, check q=2, c=0, and check if k=1 is vacuously true.\n"
        "4. Attack multi-prime n -> nQ claims and coupled recurrences for hidden circular assumptions."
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
                ["opencode", "run", "--auto", "-m", model, prompt],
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
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
        for res in ex.map(run_agent, TASKS):
            print(res, flush=True)

if __name__ == "__main__":
    main()
