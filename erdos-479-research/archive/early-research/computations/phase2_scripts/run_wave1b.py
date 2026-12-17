#!/usr/bin/env python3
"""Run Phase 2 Wave 1B OpenCode pure-reasoning mathematical specialists across 6 distinct models."""
import concurrent.futures
import os
import subprocess
import time

OUT_DIR = "erdos-479-research/agent_outputs/phase2"
os.makedirs(OUT_DIR, exist_ok=True)

SHARED_CONTEXT = (
    "IMPORTANT: Do NOT invoke any tools (no bash/python/read/glob/grep). Produce your complete, self-contained mathematical proof/report directly in your text response.\n\n"
    "EXACT DEFINITIONS:\n"
    "- A(k) = { n in Z_{>0} : n | 2^n - k } for fixed integer k != 1.\n"
    "- omega_o(n) = #{ p : p odd prime, p | n }, A_{<=r}(k) = { n in A(k) : omega_o(n) <= r }, A_{=r}(k) = { n in A(k) : omega_o(n) = r }.\n"
    "ALREADY PROVED & FORMALIZED IN ProofGen/Erdos479/*.lean:\n"
    "- erdos_479_known_infinite: A(k) infinite for k in {0, -1} union {2^i : i >= 1} union {-2^i : i >= 1}.\n"
    "- exists_gt_one_mem_A: forall k != 1, exists n > 1 in A(k) (k=3 witness: 4700063497 = 19 * 47 * 5263229).\n"
    "- odd_of_mem_A_of_odd (k odd => n odd), two_pow_dvd_k_of_mem_A (2^a | n => 2^a | k), not_dvd_of_mem_A_of_odd_prime_dvd_k (odd p | k => p !| n).\n"
    "- odd_prime_pow_dvd_k_pow_pred_sub_one: for odd prime p, p^a | n in A(k) => p^a | k^(p-1) - 1.\n"
    "- finite_mem_A_of_primeFactors_subset: for k not in {-1, 0, 1}, finite prime set S => {n in A(k) : primeFactors(n) subseteq S} finite.\n"
    "- finite_fixed_cofactor_prime_of_not_two_pow: for k not in {2^i : i >= 0} and fixed M >= 1, finitely many primes p with M*p in A(k).\n"
    "- adjoin_prime_of_dvd: n in A(k), p prime, p !| n, p | 2^n - k, k^p == k (mod n) => n*p in A(k).\n\n"
    "VERIFIED COMPUTATIONAL FACTS FROM OUR 10M SCAN:\n"
    "- Up to 2M, omega_o(n) <= 1 counts: k=2 (148935), k=4 (78501), k=16 (41550), k=256 (2807 up to 200k), k=0 (21), k=-1 (14); while k=8 has 7, k=32 has 15 (<=200k), k=-8 has 12, k=-3 has 2.\n"
    "- Up to 10M, omega_o(n) = 2 hits: k=-2 ([66, 946, 383846, 3757426]), k=-3 ([917, 3223, 62911, 326329, 395819]), k=-4 (12 hits), k=-8 (13 hits), k=6 ([10669, 6611474]), k=9 ([2228071 = 17*131063]), k=12 (5 hits), k=3 (0 <=10M; smallest >1 is 19*47*5263229 with omega_o=3).\n"
    "- k=-1: 3^m * 19 in A(-1) for m >= 2; 3^m * 87211 in A(-1) for m >= 3.\n"
    "- Multi-prime bypasses exist: n=4 in A(12) has 2^4-12=4 (no single odd p exists for 4*p), yet 4*23*1823 = 167716 in A(12); n=2 in A(6) has 2^2-6=-2, yet 2*211*15667 = 6611474 in A(6); n=2 in A(10) jumps via Q=13*641 to 16666 in A(10).\n"
    "HONESTY RULE: Mark EVERY claim strictly as PROVED, CONJECTURED, REFUTED, or OPEN/OBSTRUCTED.\n"
)

TASKS = [
    (
        "wave1b_agent2_bounded_support.md",
        "opencode/subq-savant-1.4-free",
        SHARED_CONTEXT + "\n\nTASK (Agent 2 — Bounded Odd-Prime Support Track A1 & A2):\n"
        "1. Write a COMPLETE, Lean-formalizable proof of the Track A1 Classification Theorem:\n"
        "   For integer k != 1, A_{<=1}(k) is infinite IF AND ONLY IF k in {0, -1} union {2^{2^a} : a >= 0}.\n"
        "   Cover every case with zero gaps: k=0; k=-1 (prove {n in A(-1) : omega_o(n)<=1} = {3^b : b>=0}); k = 2^{2^a} (prove 2^a * p in A(2^{2^a}) for all odd primes p); and k not in {0,-1} union {2^{2^a}} (split n=2^a vs n=2^a*p^b with b>=1, proving a <= v_2(k), p | 2^{2^a} - k != 0, and finiteness of exponent b).\n"
        "2. Write COMPLETE proofs for A_{=2}(k) infinitude in known regimes: k = -1 (via 3^m * 19, m>=2), k = 2^{2^s * p^e} (odd prime p, e>=1, via n = 2^s * p^e * q), AND k = 2 via Aurifeuillean factorization 2^{2*l} + 1 = (2^l - 2^{(l+1)/2} + 1)(2^l + 2^{(l+1)/2} + 1) for odd primes l >= 7 (verify gcd(L,R)=1, v_5(4^l+1)=1, ord_p(2)=4l for p != 5, hence pq in A(2)!).\n"
        "3. For k not in {0, -1} union {2^i : i >= 0}, analyze A_{<=2}(k) = {2^a * p^b * q^c in A(k)}: prove finiteness when min(p,q) <= X, then explain BOTH (a) the heuristic sum sum_{p<=X} (log p)/p diverging (suggesting A_{=2}(k) might even be heuristically infinite, NOT finite!) and (b) the exact Wieferich/coupled-congruence obstruction preventing any unconditional proof either way."
    ),
    (
        "wave1b_agent1_6_structural_orders.md",
        "opencode/iceman-free",
        SHARED_CONTEXT + "\n\nTASK (Agent 1 & Agent 6 — Structural Theory & Order Specialist Track A3):\n"
        "1. Write a COMPLETE, Lean-formalizable proof of the **Finite-Support-Plus-One-Prime-Power Barrier**:\n"
        "   Theorem: Let k in Z satisfy k != 0, k != -1, and forall i : N, k != 2^i (note this also excludes k = 1 = 2^0, though for k=1 A(1)={1} is finite separately!). Let S be ANY finite set of primes. Prove that\n"
        "   { n in A(k) : #{ q prime : q | n and q not in S } <= 1 }\n"
        "   is FINITE! Check ALL edge cases: k=1, q=2 not in S, c=0 (no q outside S), and whether ANY other k besides {0, -1} union {2^i : i >= 1} can escape!\n"
        "2. Deduce the **Two-Prime-Growth Corollary**: for every k not in {0, -1} union {2^i : i >= 1}, on any infinite subset of A(k), the SECOND-largest prime factor P_2^+(n) -> infinity (and hence both max(p|n) and secondMax(p|n) are unbounded)!\n"
        "3. For k = -1, prove what happens for ALL omega_o(n) = r >= 1: using Bang on 2^{3^j}+1 (or just 19, 87211, ...) prove {n in A(-1) : omega_o(n) = r} is infinite for EVERY r >= 1! Compare with k = 2^i where omega_o(2^i)+1 is infinite.\n"
        "4. Refine p^a | k^{p-1}-1 via ord_p(2), ord_{p^a}(2), and Carmichael lambda(n), detailing what structural restrictions remain true vs unproved for omega_o(n) <= r (r >= 2)."
    ),
    (
        "wave1b_agent3_multiprime_growth.md",
        "opencode/seaglass-alpha-free",
        SHARED_CONTEXT + "\n\nTASK (Agent 3 — Multi-Prime Growth Track B):\n"
        "1. Formalize the EXACT equivalence theorem for **Coprime Multi-Prime Adjoining**:\n"
        "   Given n in A(k) and Q > 0 with gcd(n, Q) = 1:\n"
        "   - General Q: n*Q in A(k) iff k^Q == k (mod n) AND Q | 2^{n*Q} - k.\n"
        "   - Squarefree Q = p_1 * ... * p_r (distinct primes not dividing n): prove n*Q in A(k) iff (k^Q == k (mod n)) AND (forall j in {1..r}, p_j | 2^{n * (Q / p_j)} - k)!\n"
        "   - Prime-power Q = p^b (p !| n, b >= 1): prove n*p^b in A(k) iff k^{p^b} == k (mod n), p | 2^n - k, AND v_p(2^{n*p^b} - k) >= b (explain when LTE yields lifting vs when ord_{p^2}(2) blocks it).\n"
        "2. Analyze **Single-Prime Bypass** (`n=2 -> 16666` for k=10, `n=4 -> 167716` for k=12, `n=2 -> 6611474` for k=6): notice two ways Q = p_1 p_2 bypasses single-prime adjoining: (i) order cancellation k^{p_1 p_2} == k (mod n) even though k^{p_j} != k (mod n), AND (ii) avoiding p_j | 2^n - k completely by making p_1 | 2^{n p_2} - k and p_2 | 2^{n p_1} - k! Prove both mechanisms cleanly, check what happens with gcd(k, n) > 1 (e.g. k even, n even!), and rigorously analyze why proving *existence* of such (p_1, p_2) infinitely often STILL hits an open exponential-congruence distribution problem!\n"
        "3. State exact sufficient conditions for a repeatable invariant I(k, n) under n -> n*Q and show why no unconditional I(k, n) works for generic k yet."
    ),
    (
        "wave1b_agent4_generalized_recurrences.md",
        "opencode/flint-40b-free",
        SHARED_CONTEXT + "\n\nTASK (Agent 4 — Generalized Recurrences & Special Cases Track C):\n"
        "1. Extract a unified structural comparison table of ALL 6 solved constructions (k=0 via 2^m; k=2 via odd p and via 2^n-1; k=-1 via 3^m; k=-2 via coupled n-1 | 2^n+1; k=2^i via n=ip; k=-2^i via Bang Phi_{2(n-i)}(2)): seed, map, preserved invariant, prime source, divisibility proof, why infinitude holds.\n"
        "2. Rigorously test whether ANY broader parameterized family admits a proof: specifically analyze:\n"
        "   - k = c * 2^i with |c| >= 3 odd (show WHY both n=ip and Bang lift n -> np fail cleanly — missing factorization 2^a(2^{n-a} +- 1) and extra ord_{odd}(c) condition);\n"
        "   - coupled invariants (a*n + b) | 2^n - d alongside n | 2^n - k when k != -2 (show algebraically that substituting m = 2^n - k into a*m + b requires algebraic identity 2^{2^n - k} - ... matching 2(2^{n-1} + 1), which forces rigid constraints satisfied by k = -2, 2 and NO general c * 2^i or odd k!);\n"
        "   - Alekseyev's identity n in A(c) => 2^r(2^n-1) in A(2^{2^r(c-1)}) and linear variants m = A*2^n + B.\n"
        "3. Conclude honestly whether any new infinite class of k is unconditionally provable via recurrence invariants, or formalize the algebraic obstruction theorem for linear-in-2^n recurrences n_{t+1} = 2^{n_t} - k."
    ),
    (
        "wave1b_agent5_independent_constructions.md",
        "opencode/nemotron-3.5-lightning-free",
        SHARED_CONTEXT + "\n\nTASK (Agent 5 — Independent Constructions & Conditional Reductions Track D):\n"
        "Work completely independently of prime-adjoining! Provide rigorous analysis on four fronts:\n"
        "1. **Generalized Non-Anchored Korselt Criterion:** For general n = prod_{j=1}^r p_j^{e_j} (not assumed squarefree), derive the exact iff condition for n in A(k) in terms of 2-adic valuation, p_j | k (impossible for odd p_j), ord_{p_j^{e_j}}(2), and discrete logs r_j = ind_2(k) mod ord_{p_j^{e_j}}(2). Explain the exact difference between k = 1 (AGP smooth-(p-1) Carmichael construction gives r_j = 0!) and k != 1 (varying nonzero discrete logs r_j).\n"
        "2. **Euclidean / Diophantine / Zsigmondy Analysis:** Evaluate Stewart's theorem (P^+(2^n - 1) and P^+(a b^n - c)), Mahler's p-adic theorem, and linear forms in logarithms: explain precisely why lower bounds on P^+(2^n - k) or |2^n - k| do NOT give n | 2^n - k.\n"
        "3. **Clean Conditional Implication:** Formulate the WEAKEST crisp arithmetic conjecture H_479 (e.g., an Artin-type / Bombieri-Vinogradov-for-2^n-k or Shifted-Exponential Equidistribution conjecture) that rigorously implies A(k) is infinite for every k != 1 (give the full conditional deduction!).\n"
        "4. Summarize honestly why no known unconditional non-adjoining method resolves k = 3, 5, -3, 6."
    ),
    (
        "wave1b_agent10_adversarial.md",
        "opencode/tinsel-alpha-free",
        SHARED_CONTEXT + "\n\nTASK (Agent 10 — Adversarial Verification & Counterexample Hunt):\n"
        "Aggressively attack EVERY theorem candidate proposed for Phase 2 and verify every edge case:\n"
        "1. **Track A1 Audit (`A_{<=1}(k)` infinite iff `k in {0, -1} union {2^{2^a} : a >= 0}`):**\n"
        "   Check k = 1 (is {0,-1} union {2^{2^a}} disjoint from {1}? Yes, a >= 0 => 2^{2^a} >= 2!), k = 0 (n = 2^a has b = 0, omega_o = 0 <= 1!), k = -1 (is p=3 unique? What about b=0 n=1?), k = 2 (a=0), k = 4 (a=1), k = 8 (NOT 2^{2^a}!), k = -2, -4, -8, -16, and check odd p | k.\n"
        "2. **Track A2 Audit (`A_{=2}(2)` and `A_{=2}(-1)`):**\n"
        "   Verify line-by-line our Aurifeuillean proof for k=2 (2^{2*l}+1 = L*R for odd prime l >= 7): check l=3 (what happens at l=3? 2^6+1 = 65 = 5*13, L=5, R=13!), l=5 (L=25=5^2! Why does v_5(4^l+1) fail at l=5?! Because 5 | l so v_5(4^5+1) = 1 + 1 = 2!!), so l >= 7 IS essential! Also check why 3^m * 19 in A(-1) needs m >= 2 (does m=1 fail? Yes: 3*19 = 57, 2^{57}+1 mod 19 = 2^3+1 = 9 != 0!).\n"
        "3. **Finite-Support-Plus-One-Prime-Power Barrier Audit:**\n"
        "   Check exact excluded set: {0, -1} union {2^i : i >= 0}! Wait: what about k = 1 = 2^0? Does Finite-Support-Plus-One-Prime-Power HOLD for k = 1 too (vacuously since A(1) = {1})?! YES! Check q = 2 not in S and c = 0 edge cases!\n"
        "4. **Multi-Prime Track B Audit:** Check whether gcd(n, Q) = 1 is strictly necessary in n*Q in A(k) <=> k^Q == k (mod n) and prod p_j | ..., and check the exact proof for even k (where gcd(k, n) > 1!)."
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
                timeout=120,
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
