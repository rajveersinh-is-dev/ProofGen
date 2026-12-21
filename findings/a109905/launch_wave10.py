"""Launch Wave 10: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_010"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, ORIGINAL Markdown research report for Project A109905 Wave 10 Agent 1:
**Average Variance / Circle-Method / Shifted-Prime Divisor-Pair Attack for Density 1 - o(1)!**
Recall the Lean-verified exact equivalence:
  a(n) > 0  <=>  exists p prime, u, v >= 1 with u + v = n and u * v = p - 1.
Equivalently, n is in the image set A = {u + v : u, v >= 1, u*v + 1 is prime}.
Waves 1-9 proved unconditionally #{n <= X : a(n) > 0} >= (1/4 - o(1)) X (Theorem PD-1D-BV) by fixing k = P_r# * m <= (log X)^2.
NOW TRY A COMPLETELY NEW 3-VARIABLE ATTACK (summing over u, v, AND n <= X!):
Let W(n) = #{(u, v) : 1 <= u <= v, u + v = n, u*v + 1 prime} (or weighted by Lambda(u*v + 1)).
1. Compute the exact heuristic first moment sum_{n <= X} W(n) = sum_{u+v <= X, u<=v} 1_{uv+1 prime} ~ X^2 / (4 log X) (verify exact constant via hyperbolic region u*v <= X^2/4 and PNT!).
2. Consider the Cauchy-Schwarz / variance bound:
     #{n <= X : W(n) > 0} >= (sum_{n<=X} W(n))^2 / sum_{n<=X} W(n)^2,
   where sum_{n<=X} W(n)^2 = #{(u1,v1,u2,v2) : u1+v1 = u2+v2 <= X, u1*v1+1 & u2*v2+1 both prime}.
   Notice the key structural change: fixing u1, u2 (or fixing delta = u2 - u1 = v1 - v2), we get TWO linear forms in n (or in v1)!
   Can we get an ASYMPTOTIC (not just 4x upper bound!) on sum_{n<=X} W(n)^2 — OR on a truncated sum with u in [1, U] where U = X^{alpha}?
   Check carefully: for u1, u2 <= U, when you sum over u1, u2 AND n <= X, you are averaging the twin-prime correlation over |b| <= U^3!
   Does **Bombieri-Vinogradov / Barban-Davenport-Halberstam / Large Sieve / dispersion / circle method (Hardy-Littlewood)** give an asymptotic for sum_{n<=X} W_U(n)^2 (giving density 1 - o(1)!!), OR does the parity barrier kill even the 3-variable average?
3. Check the exact diagonal/off-diagonal ratio for U = (log X)^2 vs U = X^{eps} vs U = X/2! (Specifically: in the average over n <= X, can you apply **circle method** to sum_{p1,p2} 1_{u1+v1 = u2+v2} where u1*v1 = p1-1, u2*v2 = p2-1?)
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 10 Agent 2:
**Maynard-Tao (2015) Weights on the Linear Tuple L_m(n) = Q_r m n + 1 - (Q_r m)^2 (Correction of Wave 6 Agent 2!).**
CRITICAL CORRECTION: Wave 6 Agent 2 wrongly dismissed Maynard-Tao saying "A109905 is quadratic, not linear"!
In fact, for fixed r >= 1, Q_r = P_r#, and fixed M >= 1, the finite family
  H_M = {L_m(n) = (Q_r m) n + (1 - (Q_r m)^2) : 1 <= m <= M}
IS a finite family of **DISTINCT, LINEAR, ADMISSIBLE** forms in n (every p <= p_r divides NO L_m(n), and for p > p_r the local root count is at most min(M, p-1) — wait, check admissibility for p <= M! Pick a subset of m in (M, 2M] that avoids 0 mod p for all p <= M, e.g., m coprime to P_s#!).
1. State Maynard's (2015) theorem accurately for an admissible k-tuple of linear forms L_1(n), ..., L_k(n) with BV level theta = 1/2:
     sum_{X <= n < 2X} (sum_{i=1}^k 1_{L_i(n) prime} - rho) w_n^2 > 0
   whenever rho < (theta / 2) * log k (for large k; i.e., rho < (1/4) log k!).
2. Apply this with rho = 1 (forcing at least 1 prime? Wait: for rho = 1, we just need k large enough that (1/4) log k > 1, i.e., k >= 55 -> actually with Maynard's exact M_k, M_k > 1 for k = 2 already — wait, k = 1 gives PNT!).
   Now compute rigorously what **LOWER BOUND ON DENSITY** #{n in [X, 2X) : exists i, L_i(n) prime} / X follows from Maynard's weighted inequality!
   Using Cauchy-Schwarz on S_1 = sum_{n in U} w_n^2 (or Hölder with S_2 = sum_{n in U} w_n^4):
   what is the exact scaling of (sum w_n^2)^2 / sum w_n^4 as k -> inf (for Selberg-Maynard weights w_n = sum_{d_i | L_i(n)} lambda_{d_1,...,d_k})?!
   BE COMPLETELY HONEST: does Maynard's weight beat **1/4 = 25.0%** unconditionally (for ANY fixed k or k -> inf)? Or does the extra factor (log R)^{...} from sum w_n^4 force the implied density to go to 0 as k -> inf (or stay < 1/4)?
3. Compare explicitly with **Theorem PD-1D-BV (25.0%)**: where does Maynard's weight lose vs win?
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, FROM-SCRATCH, zero-black-box Markdown proof of **Theorem J2-Brun** for Project A109905 Wave 10 Agent 3:
**Self-Contained Elementary Derivation of the Brun Combinatorial Sieve Inequality (Resolving Wave 9 Agent 1's Two Flags!).**
Recall Wave 9 Agent 1 flagged two items in our proof of g_2(M; A) <= K r^{11} (log r)^{14}:
- Flag 1: derive the exact main-term lower-bound error E_-(b, delta) from FIRST PRINCIPLES (no unverified display citation to "HR eq (2.1.11)")!
- Flag 2: prove explicitly the exact remainder bound |r_d| <= 2^{nu(d)} (NOT 4^{nu(d)}!), where nu(d) = #{distinct primes q | d} = omega_{ordinary}(d)!
Write out both proofs with total precision:
1. **Exact remainder bound (Flag 2):** For odd squarefree M, A in Z, and an interval I of L consecutive integers, let A_d = #{e in I : d | A - e^2} for odd squarefree d | M.
   By CRT and S_two_class_density_le (Lean-verified!), the number of solutions to e^2 == A (mod d) is rho(d) = prod_{q | d} rho(q) where rho(q) in {0, 1, 2}.
   Write L = m*d + rem (0 <= rem < d). In each complete block of length d, exactly rho(d) integers satisfy d | A - e^2; in the partial block of length rem, between 0 and rho(d) satisfy it!
   Therefore A_d = (rho(d)/d) L + r_d with **|r_d| <= rho(d) <= 2^{nu(d)}**!
   Hence sum_{d <= D, d | P(z)} |r_d| <= sum_{d <= D} 2^{nu(d)} <= sum_{d <= D} tau(d) = D log D + O(D) (in fact <= D (log D + 1)!!).
   Wait — verify that! For squarefree d, 2^{nu(d)} = tau(d) identically! Zero ambiguity!
2. **From-scratch Brun combinatorial sieve lower-bound inequality (Flag 1):**
   Let P_1, ..., P_J be disjoint sets of primes covering P(z) with sum_{q in P_j} rho(q)/q <= 2*delta + eps, and define for each d = d_1...d_J (d_j | P_j):
     chi^-(d) = 1 iff for all j = 1..J, sum_{i=1}^j nu(d_i) <= t_j, where t_j = 2*b - 1 + 2*(j - 1).
   Prove directly from the exact Möbius identity
     1_{gcd(n, P(z)) = 1} >= sum_{d | gcd(n, P(z))} mu(d) chi^-(d)
   (check the sign! By induction on J, the first failing j has odd total sum t_j + 1 = 2b + 2(j-1) = EVEN! Prove that the partial sum over d with first failing index j has positive contribution, so mu(d) chi^-(d) <= 1_{gcd=1}!)
   and bound the EXACT difference V(z) - sum_{d | P(z)} mu(d) chi^-(d) rho(d)/d by summing over the first failing index j = 1..J:
     <= sum_{j=1}^J (sum_{i=1}^j X_i)^{t_j + 1} / (t_j + 1)! * prod_{i=j+1}^J (1 + ...)
   Pin down the EXACT inequality with NO hidden constants or off-by-one errors, and verify at (b, delta) = (2, 0.25) (or (3, 0.25)) that E_- < 1/2!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 10 Agent 4:
**Exact Information-Theoretic / Entropy Obstruction for Programme B (Constructive Zero N > 10^9).**
For any hypothetical zero N > 10^9 of A109905 with minimal covering prime set Q = Q_in cup Q_ram cup Q_out:
- |Q_in| + |Q_ram| <= (1 + 2/log_2 5) log_2 N + o(1) ~ 1.8614 log_2 N (Lean-verified).
- |Q_out| >> N^{1/5} / (log N)^{8/5} (DHR J2) or >> N^{1/11} / (log N)^{14/11} (self-contained Brun J2).
- |S(N)| = (N_N - 1 + 1_{4|N})/2 >> N / (loglog N)^2 (Lean-verified symmetry + Mertens).
Analyze rigorously:
1. **Entropy / counting cost of covering S(N) by Q_out:**
   For each prime q in Q_out, q kills at most 2 residue classes mod q, so the uncovered fraction after applying Q_out is heuristically prod_{q in Q_out} (1 - 2/q) (by independence / CRT!).
   To reduce |S(N)| ~ N / (loglog N)^2 below 1 via CRT alone, we need prod_{q in Q_out} (1 - 2/q) < (loglog N)^2 / N, i.e.,
     sum_{q in Q_out} 2/q >= log N - 2 logloglog N + O(1)!
   By Mertens (sum_{q <= Y} 2/q = 2 loglog Y + O(1)), if Q_out contains ALL primes <= Y, we need
     2 loglog Y >= log N  ==>  Y >= exp(N^{1/2} / C)  (TOTALLY IMPOSSIBLE since q <= N/2 + 1!).
   Wait — double-check that! Even if you take ALL primes <= N/2 + 1, sum_{q <= N/2} 2/q ~ 2 loglog N, so prod_{q <= N/2} (1 - 2/q) ~ c / (log N)^2!
   So how DO actual zeros N in {6, 30, 54} (and in the heuristic E ~ exp(-N/(4 log N))) happen?
   They do NOT use CRT independence alone — **they happen by the rare event that ALL ~ N/(2 log N) values P_N(k) happen to hit a prime <= N/2+1, each failing with probability ~ 1 - 1/log N!**
2. **Sharp consequence for Programme B:**
   Prove rigorously that for ANY fixed integer N >= 2, the union bound over Q_out of *all* primes q <= N/2 + 1 satisfies prod_{q <= N/2} (1 - 2/q) ~ c / (log N)^2 (NOT 1/N!).
   Therefore NO "typical" choice of Q_out of size o(N/log N) can cover S(N) by CRT density alone — wait, compare the EXACT average number of hits per k in S(N) from primes q in [3, N/2+1] with chi_D(q) = +1:
     sum_{q <= N/2, chi_D(q)=1} 2/q ~ (1/2) * 2 loglog N = loglog N -> inf!
   Wait: check the Poisson probability of hitting 0 primes when mean is loglog N: exp(-loglog N) = 1/log N! Raised to |S(N)| ~ N/(loglog N)^2, that gives (1 - 1/log N)^{N/(loglog N)^2} ~ exp(-N / (log N (loglog N)^2))!
3. Compare that with our exact Wave 7 heuristic exp(-N/(4 log N)) and check the **exact** reason there is a (loglog N)^2 discrepancy (the correlation of `P_N(k)` with `p | N`, plus small primes in `Q_in` vs `Q_out`!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. shifted_prime_centered_iff (3-variable equivalence for Wave 10 Agent 1!):
   for n, p, u, v : Nat with 1 <= u, u <= v, 1 <= p:
   (u + v = n ∧ u * v = p - 1) ↔ (u + v = n ∧ 4 * p = n ^ 2 + 4 - (v - u) ^ 2).
2. brun_s0_bound_rational (exact rational upper bound backing Theorem J2-Brun, b = 2, delta = 1/4!):
   Using the exact rational lower bound 1 + 1/4 + (1/4)^2 / 2 = 41/32 <= exp(1/4) (wait: just state it cleanly in Q for any e_val : Q with 41/32 <= e_val!):
   for e_val : Q with (41 : Q) / 32 <= e_val,
   (2 * 2 - 1 : Q) + 2 / (e_val - 1) < 11!
   (Check: 3 + 2 / (9/32) = 3 + 64/9 = 91/9 = 10.111... < 11!! Pure rational arithmetic, ZERO Real.exp!)
3. tau_eq_two_pow_card_primeFactors_of_squarefree (backing Flag 2 of Theorem J2-Brun!):
   for d : Nat with Squarefree d, (Nat.divisors d).card = 2 ^ d.primeFactors.card.
4. Q_disjoint_partition: for N : Nat and Q : Finset Nat, the three subsets
   Q_in = Q.filter (· ∣ N),
   Q_ram = Q.filter (fun q => q ∣ N^2 + 4 ∧ ¬ q ∣ N),
   Q_out = Q.filter (fun q => ¬ q ∣ N ∧ ¬ q ∣ N^2 + 4)
   are pairwise disjoint and their union equals Q!
5. P_two_mul_three_pow_four_mul_le: for b >= 1 and 1 <= k <= 3^b,
   4 * P (2 * 3 ^ b) k <= 4 * 9 ^ b + 4.
Conclude with a 3-line summary.""",
}

for idx, txt in PROMPTS.items():
    (W / f"PROMPT_{idx}.md").write_text(txt, encoding="utf-8")


def run_stream(idx: int) -> dict:
    msg = PROMPTS[idx]
    jsonl_path = W / f"AGENT{idx}_stream.jsonl"
    t0 = time.monotonic()
    cmd = [
        "opencode",
        "run",
        "--model",
        "subquadratic/subq-savant-1.4#high",
        "--archived",
        "--format",
        "json",
        "--title",
        f"A109905-W10-A{idx}",
        msg,
    ]
    with jsonl_path.open("w", encoding="utf-8") as f:
        try:
            p = subprocess.run(
                cmd,
                cwd=str(ROOT),
                stdin=subprocess.DEVNULL,
                stdout=f,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=360,
            )
            rc = p.returncode
        except subprocess.TimeoutExpired:
            rc = -1
    elapsed = round(time.monotonic() - t0, 2)
    texts = []
    for line in jsonl_path.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            obj = json.loads(line)
            if obj.get("type") == "text":
                texts.append(obj["part"]["text"])
        except Exception:
            pass
    body = "".join(texts)
    if len(body) > 200:
        (W / f"AGENT{idx}.md").write_text(body, encoding="utf-8")
    return {"agent": idx, "exit": rc, "elapsed_s": elapsed, "bytes": len(body)}


def main() -> None:
    t0 = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as ex:
        res = sorted(ex.map(run_stream, range(1, 6)), key=lambda r: r["agent"])
    summary = {
        "wave": 10,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
