#!/usr/bin/env python3
"""Run Phase 3 Cycle 1 OpenCode specialists (max 5 in parallel)."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase3"
os.makedirs(OUT_DIR, exist_ok=True)

SHARED_CONTEXT = (
    "IMPORTANT: Do NOT invoke any tools (no bash/python/read/glob/grep). Produce your complete, self-contained mathematical proof/analysis directly in your text response.\n\n"
    "CAMPAIGN: Phase 3 — Operation Erdős Closure (Target: Erdős Problem 479).\n"
    "EXACT TARGET: Prove or isolate exact obstructions for:\n"
    "  forall k in Z, k != 1 => A(k) = { n >= 1 : n | 2^n - k } is infinite.\n"
    "ALREADY VERIFIED & FORMALIZED IN ProofGen/Erdos479/*.lean (Phase 1 & Phase 2):\n"
    "- erdos_479_known_infinite: A(k) infinite for k in {0, -1} union {2^i : i >= 1} union {-2^i : i >= 1}.\n"
    "- exists_gt_one_mem_A: forall k != 1, exists n > 1 in A(k) (k=3: 4700063497 = 19 * 47 * 5263229).\n"
    "- Local obstructions: k odd => n odd; 2^a | n => 2^a | k; odd p | k => p !| n.\n"
    "- odd_prime_pow_dvd_k_pow_pred_sub_one: for odd prime p, p^a | n in A(k) => p^a | k^(p-1) - 1.\n"
    "- finite_mem_A_of_primeFactors_subset: for k not in {-1,0,1}, finite S => {n in A(k) : primeFactors(n) subseteq S} finite.\n"
    "- finite_fixed_cofactor_prime_of_not_two_pow: for k != 2^i and fixed M >= 1, finitely many primes p with M*p in A(k).\n"
    "- A_le_one_infinite_iff: A_{<=1}(k) infinite iff k in {0, -1} union {2^{2^a} : a >= 0}.\n"
    "- A_neg_one_omegaO_eq_infinite (all r >= 1), A_two_omegaO_eq_two_infinite (Aurifeuillean 2^{2l}+1 = L_l R_l, l>=7 prime),\n"
    "  A_two_pow_mul_odd_prime_pow_omegaO_eq_two (k = 2^{2^s * p^e}).\n"
    "- finite_mem_A_of_primeFactors_sdiff_card_le_one & two_primes_gt_of_infinite_subset_A:\n"
    "  for k not in {0, -1} union {2^i : i >= 0}, {n in A(k) : #(primeFactors(n) \\ S) <= 1} is finite, so P_2^+(n) -> infinity.\n"
    "- adjoin_coprime_iff: for n in A(k), Q > 0, gcd(n, Q)=1: n*Q in A(k) iff k^Q == k (mod n) and Q | 2^{n*Q} - k.\n"
    "- adjoin_squarefree_finset_iff: for squarefree Q = prod_{p in P} p (p !| n): n*Q in A(k) iff k^Q == k (mod n) and forall p in P, p | 2^{n*(Q/p)} - k.\n"
    "- bypass_ten_witness: 2*13*641 in A(10) while 2*13, 2*641 not in A(10).\n"
    "- bypass_twelve_witness: 4*23*1823 in A(12) while forall p !| 4, 4*p not in A(12).\n"
    "- ngai_lam_wong_step (k=-2 coupled n-1 | 2^n+1) and alekseyev_map_mem_A (2<=c or r=0 => 2^r(2^n-1) in A(2^{2^r(c-1)})).\n\n"
    "STRICT INTEGRITY RULES:\n"
    "- Label EVERY claim explicitly: [PROVED], [CONJECTURED], [HEURISTIC], [REFUTED], or [OPEN/OBSTRUCTED].\n"
    "- Never assume Dirichlet gives primes dividing 2^n - k, never invoke circular prime-existence, never extrapolate k=2 or one step to arbitrary k or infinite iteration.\n"
)

TASKS = [
    (
        "cycle1_trackA_two_prime_r_support.md",
        "opencode/subq-savant-1.4-free",
        SHARED_CONTEXT + "\n\nROLE: Two-Prime & Bounded-Support Specialist (Track A1, A2, A3).\n"
        "1. **Track A1 — Complete A_{=2}(k) for k = 2^i and k = -2^i:**\n"
        "   - Check whether n = 2^s * p * q with Aurifeuillean primes p | L_l, q | R_l (ord_p(2) = ord_q(2) = 4l, l >= 7 prime) proves A_{=2}(2^{2^s}) is INFINITE for EVERY s >= 1 (e.g. k=4, 16, 256)! Verify every divisibility condition (2^s <= 2^s pq, 4l | p-1 | pq-1 | 2^s(pq-1), omega_o = 2) with zero gaps!\n"
        "   - What about k = 2^i with omega_o(i) >= 2 (e.g. i = 15) and k = -2^i (i >= 1)? Can A_{=2}(k) be proved infinite or finite, or what is the exact obstruction?\n"
        "2. **Track A2 & A3 — Strengthening r=1 outside S to r=2 outside S:**\n"
        "   For generic k not in {0, -1} union {2^i : i >= 0} and finite prime set S, analyze:\n"
        "     T_{S,2}(k) = { n in A(k) : #(primeFactors(n) \\ S) <= 2 }.\n"
        "   - Does the Phase 2 proof for r=1 generalize to r=2? Explain EXACTLY why or why not! (Specifically: n = M * p^b * q^c with primeFactors(M) subseteq S gives bounded M <= M_max, and p | 2^{M q^c} - k, q | 2^{M p^b} - k, which no longer bounds p or q individually when BOTH p, q vary!)\n"
        "   - Derive the EXACT coupled system for n = M * p^b * q^c in A(k) (orders, discrete logs, Wieferich bounds p^b | k^{p-1}-1, and divisibility of 2^{M q^c} - k).\n"
        "   - Determine whether ANY subcase of r=2 (e.g., if p, q share the same order mod 2, or if b >= 2, or if ord_p(2) divides something fixed) IS provably finite or infinite!"
    ),
    (
        "cycle1_trackB_multiprime_extension.md",
        "opencode/seaglass-alpha-free",
        SHARED_CONTEXT + "\n\nROLE: Multi-Prime Construction Specialist (Track B1, B2, B3).\n"
        "1. **Track B1 — Exact Composite & Prime-Power Adjoining Equivalences:**\n"
        "   Given n in A(k) and Q = prod_{j=1}^r p_j^{e_j} > 1 with gcd(n, Q) = 1:\n"
        "   - State and prove the exact iff condition for n*Q in A(k), separating:\n"
        "     (i) old modulus compatibility: k^Q == k (mod n),\n"
        "     (ii) prime-level necessity: for each j, p_j | 2^{n * (Q / p_j^{e_j})} - k,\n"
        "     (iii) prime-power lifting when e_j >= 2: why p_j | 2^{n * (Q / p_j^{e_j})} - k is NOT enough and what exact condition on v_{p_j}(2^{nQ} - k) >= e_j (plus p_j^{e_j} | k^{p_j-1} - 1) is required.\n"
        "2. **Track B2 — Deep Dissection of Bypass Witnesses:**\n"
        "   Analyze 16666 = 2 * 13 * 641 in A(10) and 167716 = 4 * 23 * 1823 in A(12):\n"
        "   - Why does single-prime adjoining fail from n=2 (k=10) and n=4 (k=12)?\n"
        "   - Look closely at k=12, n=4: notice 4 | 12, so 12^Q == 0 == 12 (mod 4) holds for EVERY odd Q >= 1! What about k=10, n=2: 2 | 10 so 10^Q == 0 == 10 (mod 2) holds for EVERY Q >= 1!\n"
        "   - More generally: when does k^Q == k (mod n) hold AUTOMATICALLY or under a simple modular condition on Q (e.g. Q == 1 (mod ord_{odd(n)}(k)) when gcd(k, odd(n)) = 1, or more generally gcd(k, n) factors)?\n"
        "3. **Track B3 — Search for a Repeatable Multi-Prime Extension Theorem:**\n"
        "   Can we define an invariant I(k, n) so that (k, n, I) -> (n*Q, I') repeats infinitely?\n"
        "   Analyze rigorously what happens at Step 2 from 4 * 23 * 1823 in A(12) or 2 * 13 * 641 in A(10): what congruence Q' must satisfy mod n, and what coupled divisibility Q' | 2^{n Q'} - k demands. Identify the EXACT obstruction to proving existence of Q (either squarefree or composite) unconditionally."
    ),
    (
        "cycle1_trackB4_reverse_engineering.md",
        "opencode/iceman-free",
        SHARED_CONTEXT + "\n\nROLE: Multiplicative-Order & Reverse Construction Specialist (Track B4).\n"
        "Do NOT restrict to extending a fixed seed n! Try designing the prime factors and exponents FIRST.\n"
        "1. **Shared-Order & Smooth-Order Designs:**\n"
        "   Suppose we try n = 2^a * prod_{j=1}^r p_j where all ord_{p_j}(2) divide some chosen modulus L (or equal d_j).\n"
        "   - Derive the exact compatibility conditions on (a, d_j, ind_2(k) mod d_j) for n in A(k).\n"
        "   - Test the Alford-Granville-Pomerance analogy: why does AGP work for Carmichael numbers (k=1: target residue 1 mod d_j for all j) yet break for k != 1 (target residue ind_2(k) mod d_j varies with p_j)?\n"
        "   - Can we force ind_2(k) to be uniform or controlled by picking p_j from prime divisors of a structured algebraic family f(m) (e.g. 2^m - k, k^t - 1, cyclotomic polynomials, or binomial differences)? Prove rigorously what succeeds vs what fails!\n"
        "2. **2-adic Alignment Trick:**\n"
        "   For k = c * 2^a (c odd, |c| >= 3), if we fix the 2-part 2^a | n, then the 2-adic constraint is satisfied. Analyze whether choosing primes p_1, ..., p_r dividing 2^{2^a * T} - k for a well-chosen T can ever self-consistently force prod p_j == T (mod lcm(ord_{p_j}(2)))!"
    ),
    (
        "cycle1_trackC_recurrences_generalized.md",
        "opencode/flint-40b-free",
        SHARED_CONTEXT + "\n\nROLE: Recurrence & Coupled-Invariant Specialist (Track C1, C2, C3).\n"
        "1. **C1 — Generalizing Ngai-Lam-Wong (k = -2):**\n"
        "   In ngai_lam_wong_step, n_{t+1} = 2^{n_t} + 2 preserves: n even, n | 2^n + 2, AND (n-1) | 2^n + 1.\n"
        "   Test whether ANY 2-parameter or r-component coupled invariant (n, m_1, ..., m_s) | (F_0(2^n), ..., F_s(2^n)) can close under n -> alpha * 2^{beta n} + gamma (or rational/polynomial transforms of 2^n) for ANY k not in {0, -1, +-2^i}!\n"
        "   Give an algebraic proof or obstruction showing WHY or WHERE closure fails (check specifically k = -4, -6, 3, 5, 6, 10, 12).\n"
        "2. **C2 — Embedding Alekseyev's Identity:**\n"
        "   In alekseyev_map_mem_A: n in A(c) => 2^r (2^n - 1) in A(2^{2^r(c-1)}) (for 2<=c or r=0).\n"
        "   Investigate all algebraic generalizations of the form f(n) = A * (2^{B n} - C) or A * 2^n + B mapping A(c) into A(c'): prove exact necessary algebraic conditions on (A, B, C, c, c') and determine whether any nontrivial transformation preserves a non-2-power target c' = c or cycles back to k not in {0, -1, +-2^i}.\n"
        "3. **C3 — Period-t or Multi-State Arithmetic Recurrences:**\n"
        "   Explore whether a state vector (n, c_1, ..., c_m) with order/valuation side-conditions can produce an infinite sequence in A(k) for a single new k outside {0, -1, +-2^i}."
    ),
    (
        "cycle1_trackDE_closing_theorems.md",
        "opencode/nemotron-3.5-lightning-free",
        SHARED_CONTEXT + "\n\nROLE: Algebraic/Analytic Number Theorist & Closing-Theorem Architect (Track D & E).\n"
        "1. **Weakest Closing Theorems:**\n"
        "   Formulate 3 distinct candidate theorems T_1, T_2, T_3 (increasingly weak/targeted) each of which rigorously implies Erdos 479 for all k in K_remaining:\n"
        "   - e.g. T_1 (Multi-Prime Adjoining Existence), T_2 (Two-Prime Coupled Existence A_{=2}(k) infinite, or bounded omega_o), T_3 (Smooth/Order-Controlled Divisor Existence in shifted exponentials 2^n - k).\n"
        "   For each T_i: prove T_i => Erdos 479 without circularity, compare its strength against known theorems (Stewart, Baker-Wustholz, Schinzel, Zsigmondy), and test if T_i could be FALSE (e.g., check T_2 at k=3!).\n"
        "2. **Conditional Reductions (GRH / Artin / Elliott-Halberstam):**\n"
        "   Carefully test: Does the Generalized Riemann Hypothesis (GRH) + Artin's conjecture (or Hooley 1967) actually suffice to prove A(k) is infinite for generic k (say k=3 or k=5)?\n"
        "   BE BRUTALLY HONEST: Even under GRH, if we know the density of primes p with ord_p(2) = p-1 or ind_2(k) in a residue class, does that solve n | 2^n - k (where ALL prime factors of n must simultaneously have compatible orders/residues)? Trace the exact gap! If GRH alone is NOT obviously enough, state why and identify what stronger conjecture (e.g. uniform distribution of prime factors of 2^n - k or Bombieri-Vinogradov for shifted exponentials) IS needed."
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

if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
        for res in ex.map(run_agent, TASKS):
            print(res, flush=True)
