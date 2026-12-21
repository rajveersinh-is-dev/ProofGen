"""Launch Wave 9: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_009"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write the complete, self-contained Markdown proof audit for Project A109905 Wave 9 Agent 1:
**Theorem J2-Brun (Self-Contained, Zero DHR Root-Finding!): g_2(M; A) <= K r^{11} (log r)^{14}.**
Recall Wave 8 fixed the exact kappa = 2 Brun combinatorial sieve (Halberstam-Richert Theorem 2.1):
- Partition odd primes q in [C_1, z) (with fixed constant C_1 large enough that sum_{q in P_j} 2/q <= 2*delta + eps) into geometric intervals P_j = [z_j, z_{j-1}) with log z_j = e^{-j*delta} log z.
- Lower-bound truncation keeps omega(d_1)+...+omega(d_j) <= 2*b - 1 + 2*(j-1) (for all j = 1..J).
- Exact geometric level: s_0 = (2*b - 1) + 2/(e^delta - 1). At (b, delta) = (2, 0.25): s_0 = 10.04 < 11!
- Exact Python check of sum_{j>=1} exp(2j*delta) * (2j*delta)^{2b+2(j-1)} / (2b+2(j-1))! gave E_bound = 0.0186 < 0.5 at (b, delta) = (2, 0.25)!
Audit EVERY SINGLE STEP rigorously:
1. Check whether the finite cutoff C_1 (sifting only primes q >= C_1) changes V(z) only by a fixed positive constant prod_{q < C_1} (1 - 2/q)^{-1} = O(1), AND ensures V(z_j)/V(z_{j-1}) <= exp(2*delta + eps) uniformly for ALL j = 1..J!
2. Check whether the actual Halberstam-Richert Thm 2.1 eq (2.1.11) matches our formula sum_{j>=1} exp(S_j) * S_j^{T_j} / T_j! (OR if there is a missing factor like (e^{2*delta} - 1), or a factor of 2, or an extra factorial term - BE RUTHLESS!).
3. Check the worst-case odd squarefree M with r = omega(M) >= 2: replacing M by the product of the first r odd primes <= z = p_{r+1} ~ r log r, is V(z) >= c / (log r)^2? And check the remainder R = sum_{d|P(z), d<=z^{11}} 2^{omega(d)} <= C z^{11} log z.
4. Check L = K r^{11} (log r)^{14} gives L * V(z) >> K r^{11} (log r)^{12} >> z^{11} log z >= 4 R, hence S(A, P, z) >= (1/4) L V(z) >= 1!
5. Derive the exact self-contained Horn I elimination and |Q_out| >> N^{1/11}/(log N)^{14/11}, max Q >> N^{1/11}/(log N)^{3/11}.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 9 Agent 2:
**Explicit 1-Step Buchstab Upper Bound Beyond 4 (Can BV-Only Push Global Density Past 25.0%?).**
Recall Theorem PD-1D-BV proves liminf #{n <= X : a(n) > 0}/X >= 1/4 = 25.0% unconditionally using 1D Selberg + BV on
  A = {a p + b : p <= k_1 X, p == 1 (mod k_1)}
with z = X^{1/4}/(log X)^{B/2}, D = X^{1/2}/(log X)^B, giving |A_{m_1} cap A_{m_2}| <= (4 + o(1)) S'(k_1, k_2) X / (log X)^2.
NOW TRY TO BEAT 4 USING *ONLY* STANDARD BOMBIERI-VINOGRADOV (NO BFI, NO unverified citations!):
1. Recall the exact 1-step Buchstab identity for 2 < z_1 < z_2 = X^{1/2}:
     S(A, P, z_2) = S(A, P, z_1) - sum_{z_1 <= q < z_2} S(A_q, P, q).
   Here S(A, P, z_1) is bounded ABOVE by linear sieve F(s_1) (s_1 = log D / log z_1), and S(A_q, P, q) is bounded BELOW by linear sieve f(s_q) (s_q = log(D/q) / log q)!
2. Plug in the exact classical 1D linear sieve formulas (kappa = 1, Iwaniec-Kowalski Theorem 11.12):
   - F(s) = 2 e^gamma / s  for 1 <= s <= 3,
   - f(s) = 2 e^gamma log(s - 1) / s  for 2 <= s <= 4!
   Check s_1 = 3 (z_1 = D^{1/3}): gives 4 / log X (exact tie with Selberg at s = 2!).
   Check s_1 = 4 (z_1 = D^{1/4}): F(4) = (2 e^gamma / 4)(1 + int_2^3 log(t-1)/t dt) minus int_{1/4}^{1/3} f(1/u - 1) du / u^2 — does switching to F(4) minus the f-integral beat 4, OR does 4 = 2/theta (theta = 1/2) equal the linear-sieve infimum with BV alone?
3. Check the exact role of Chen's switching (q_1 q_2 = a p + b, using ONLY BV level 1/2, NO BFI!) for getting Chen's 1978 constant 7.8342 C_2 (= 3.9171 * S -> 25.5%!). Verify this mechanism honestly.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, rigorous, textbook-clean Markdown proof of the three remaining analytic helper lemmas inside **Theorem PD-1D-BV** for Project A109905 Wave 9 Agent 3:
1. **Lemma A (Divisor-sum bound):** Prove rigorously that for all D >= 2,
     sum_{d <= D} mu^2(d) * 9^{omega(d)} / phi(d) <= prod_{p <= D} (1 + 9/(p-1)) <= prod_{p <= D} (1 - 1/p)^{-9} << (log D)^9,
   using Bernoulli's inequality (1 + 9/(p-1)) <= (1 + 1/(p-1))^9 = (1 - 1/p)^{-9} and Mertens' theorem!
   Then use phi(k_1 d) >= phi(k_1) phi(d) to deduce the first Cauchy-Schwarz factor is << (k_1 / phi(k_1))^{1/2} X^{1/2} (log X)^{9/2} << X^{1/2} (log X)^5!
2. **Lemma B (Tail convergence of the primorial-index ratio):** Prove rigorously that
     prod_{p > p_r} E[S_p]^2 / E[g_p']  ->  1   as r -> inf,
   where E[S_p] = 1 + 1/(p(p-1)), E[g_p] = 1 + (3p - z_p - 2)/(p(p-1)^2) (z_p in {0, 2}), and the extra q | k_1, q nmid k_2 factor gives E[g_p'] <= E[g_p] * (1 + 1/(p(p-1)))!
   (Use absolute convergence of sum_p 1/p^2 < inf.)
3. **Lemma C (Small-value and 2K-cutoff bounds):** Prove rigorously that for K = floor((log X)^2), M = floor(K / Q_r), z = X^{1/4}/(log X)^{B/2}:
   - #{n in [1, 2K) : a(n) > 0} <= 2K = o(X),
   - for each pair (m_1, m_2), #{n in [2K, X] : P_n(k_1) <= z or P_n(k_2) <= z} <= 2z + 2 = o(X / M^2)!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, honest Markdown research report for Project A109905 Wave 9 Agent 4:
**Deep Unexplored Programme B Angles: Smoothness of prod P_N(k), Baker/Thue-Mahler, & Exact Quantitative Gap.**
For a hypothetical zero N > 10^9 of A109905, every P_N(k) (1 <= k <= floor(N/2)) is composite, so its smallest prime factor satisfies q <= N/2 + 1 (Lean-verified).
Investigate three genuinely fresh angles:
1. **Smoothness of prod_{k=1}^{floor(N/2)} P_N(k):**
   For each k, P_N(k) = k(N-k)+1 <= N^2/4 + 1 is composite, so its smallest prime factor is <= N/2 + 1, yet it can have a prime factor > N/2 + 1! Check what exact fraction of P_N(k) can be Q-smooth vs merely having a small factor, and whether Dickman's rho(2) = 1 - log 2 = 0.3069 limits any smoothness contradiction.
2. **Simultaneous Pell/norm equations & Baker's linear forms in logarithms:**
   From 4 P_N(k) + (N - 2k)^2 = N^2 + 4, suppose Q is a small covering set (say |Q| = r). Distinguish carefully between Q-smooth (all factors in Q, false for P_30(12) = 7*31!) vs having a factor in Q (A109905!). State explicitly whether S-unit / Thue-Mahler applies to A109905 or ONLY to the stronger (false) Q-smooth condition!
3. **Exact quantitative summary of the Programme A vs Programme B gap:**
   Given everything established across Waves 1-9, state the 2-3 sharpest concrete open sub-problems (labelled with Discovery Class 1-5 and Problem Difficulty 1-5!) that could genuinely advance A109905 toward terminal resolution (Outcome A or Outcome B).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. surv_nonempty_of_prime_ge_five: for any prime n >= 5, k = 2 lies in the survivor set
   (Finset.Icc 1 (n / 2)).filter (fun k => forall p in Finset.Icc 1 n, p.Prime -> p | n -> not p | P n k),
   hence S(n) is Nonempty!
2. a_pos_of_six_mul_prime_sub: for m >= 2, if 36 * (m - 1) + 1 is prime, then 0 < a (6 * m)!
3. surv_two_mod_four_nonempty_of_card_ge_three: for even n >= 2 with not 4 | n, if 3 <= S_all(n).card, then (S_half n).Nonempty.
4. selberg_bernoulli_factor_le: for any p : Rat with 2 <= p,
   (1 + 9 / (p - 1)) <= (1 + 1 / (p - 1)) ^ 9.
5. phi_mul_ge_mul_phi: for any a, b : Nat, a.totient * b.totient <= (a * b).totient.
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
        f"A109905-W9-A{idx}",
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
        "wave": 9,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
