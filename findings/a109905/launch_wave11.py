"""Launch Wave 11: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_011"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write the FINAL, COMPLETE, ZERO-BLACK-BOX proof of **Theorem J2-Brun** for Project A109905 Wave 11 Agent 1:
  There exists an absolute constant K > 0 such that for every odd squarefree M with r = omega(M) >= 2
  and every integer A,
    g_2(M; A) <= K * r^{11} * (log r)^{14}.
Use Antigravity's verified 5-step V(z_j)-cancellation proof (NO Halberstam-Richert display citation!):
- Partition odd primes q in [C_1, z) (where C_1 is chosen large enough that for geometric blocks
  P_j = [z_j, z_{j-1}) with log z_j = e^{-j * delta} log z, we have sum_{q in P_j} 2/q <= 2*delta + eps
  AND prod_{q in P_j} (1 - 2/q)^{-1} <= exp(2*delta + eps) uniformly for ALL j = 1..J!).
- Set b = 2, delta = 0.25, eps = 0.01, t_j = 2*b - 1 + 2*(j - 1) = 2*j + 1 (1-indexed j = 1..J), so T_j = t_j + 1 = 2*j + 2.
- Step 1 (Möbius inequality): 1_{gcd(n, P(z)) = 1} >= sum_{d | gcd(n, P(z))} mu(d) chi^-(d)
  (using exact binomial identity sum_{m=K}^{Y} (-1)^{m-K} C(Y, m) = C(Y-1, K-1) >= 0 and (-1)^{t_j + 1} = +1).
- Step 2 (Exact V(z_j) cancellation): for first failing index j, the sum over e | P_{>j} equals V(z_j) identically!
  Dividing by V(z) = V(z_j) * prod_{i <= j} prod_{q in P_i} (1 - rho(q)/q) cancels V(z_j) EXACTLY!
- Step 3 (Exact tail bound):
  (V(z) - sum mu(d) chi^-(d) rho(d)/d) / V(z) <= sum_{j=1}^J (V(z_j)/V(z)) * (S_j^{T_j} / T_j!)
  <= sum_{j=1}^J exp(j * (2*delta + eps)) * (j * (2*delta + eps))^{2*j + 2} / (2*j + 2)!.
  Note the verified numerical sum is <= 0.023881 < 1/2!
- Step 4 (Geometric support bound): every d with chi^-(d) = 1 has log d <= (2*b - 1 + 2/(e^delta - 1)) log z.
  With 41/32 <= e^{1/4} (Lean-verified brun_s0_bound_rational!), s_0 <= 91/9 = 10.111... < 11, so d <= z^{11}!
- Step 5 (Remainder & assembly): |r_d| <= rho(d) <= 2^{nu(d)} = tau(d) (Lean-verified!), so
  R <= sum_{d <= z^{11}} tau(d) <= C * z^{11} log z. With z = p_{r+1} ~ r log r, V(z) >= c / (log r)^2,
  so L = K * r^{11} * (log r)^{14} gives (1/2) L V(z) - R >= (1/4) L V(z) >= 1!
CHECK EVERY SINGLE STEP FOR ANY SUBTLE GAP (especially: prove Step 3's sum over a | P_{<j} and d_j | P_j gives <= S_j^{T_j} / T_j!, and check the asymptotic ratio of the j-th term e^{0.51} * (e * 0.51 / 2)^2 < 1!).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown report for Project A109905 Wave 11 Agent 2:
**Chen (1978) Switching for 25.0% -> 25.5% (BV-Only Uniformity Audit).**
Recall:
- Wave 9 proved 1-step Buchstab at BV level theta = 1/2 is identically flat at 4 (25.0% global density for A109905).
- Our exact pair count for k_1 = Q_r m_1, k_2 = Q_r m_2 <= K = floor((log X)^2) is:
    #{p <= k_1 X : p == 1 (mod k_1), (a p + b) / c prime},
  where g = gcd(k_1, k_2), a = k_2/g, c = k_1/g, b = (k_1 - k_2)(1 + k_1 k_2)/g, gcd(a, b) = 1.
Audit ruthlessly whether **Chen's (1978) / Pan's (1978) / Bombieri-Davenport (1966) BV-only improvement** of twin primes from 8 C_2 (= 4 * S) to 7.8342 C_2 (= 3.9171 * S) — or **Chen's 1973/1978 upper-bound sieve** (note: do NOT confuse Chen's LOWER bound for P_2 with Chen's UPPER bound for twin primes!) — applies to our sequence A = {(a p + b)/c : p <= k_1 X, p == 1 (mod k_1)}!
1. State precisely HOW Chen (1978) beat 8 C_2 using ONLY Bombieri-Vinogradov (theta = 1/2): was it Chen's weighted/bilinear sieve on p + 2 = q_1 q_2, OR **Bombieri-Davenport's (1966)** theorem (which got 8 C_2, NOT < 8 C_2!), OR **Pan's (1978) / Chen's (1978) 7.8342 C_2** (which uses Chen's switching identity + a 1-parameter weighted sieve, still at BV level 1/2)?
2. Check explicitly what modulus q appears in the switched sum #{p_1 p_2 = (a p + b)/c : p_1 in [X^{1/3}, X^{1/2}]} when we write p = k_1 m + 1 and sift p by q <= X^{1/4}!
   Notice: the upper limit of (a p + b)/c is Y = k_2 X <= K X = X (log X)^2. Does the BV range Y^{1/2} / (log Y)^B absorb BOTH k_1 <= (log X)^2 AND |b| <= (log X)^6?
3. Be 100% honest: if Chen's 7.8342 C_2 uses any theorem beyond standard BV (e.g. a double-large-sieve or mean-value theorem of Halberstam-Richert Ch. 9 / Pan's mean value theorem), state its EXACT hypothesis and mark it PROVED vs CANDIDATE vs CITATION_GAP.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 11 Agent 3:
**Is 25.0% the Exact Ceiling of All Linear-Form BV Second-Moment Methods for A109905?**
We established unconditionally:
  liminf_{X -> inf} #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%  (Theorem PD-1D-BV),
using the linear forms L_m(n) = Q_r m n + 1 - (Q_r m)^2 for 1 <= m <= M = floor((log X)^2 / Q_r).
Analyze rigorously whether ANY modification of the index set, weights, or residue classes can push this past 25.0% using ONLY BV (theta = 1/2) + Selberg upper bound:
1. **Optimal residue class r_0 mod Q_r for k:** Show that r_0 = 0 (i.e. Q_r | k) maximizes C_r and minimizes Var(S_r) over ALL residue classes mod Q_r! (Check p = 2 and odd p: if p nmid r_0, then P_n(k) = 0 mod p hits 1 class of n mod p instead of 0 classes, strictly lowering the 1st-moment factor at p from p/(p-1) to 1 + 1/(p(p-1))!)
2. **Non-uniform weights w_m on 1 <= m <= M:** Prove that once Q_r = P_r# is fixed and r -> inf, the 2nd-moment ratio
     (sum w_m E[1_{L_m prime}])^2 / (sum_{m1, m2} w_{m1} w_{m2} * 4 S'(k_1, k_2) / (log X)^2)
   is ALREADY bounded above by 1/4 * (1 + O(1/p_r)) for ALL nonnegative weight vectors w_m >= 0! (Because S'(k_1, k_2) >= 1 - O(1/p_r) uniformly for all pairs, so no weighting beats uniform w_m = 1!)
   WAIT — check if S'(k_1, k_2) can be < 1 for small pairs (e.g., k_1 = Q_r m_1, k_2 = Q_r m_2 with p | k_1 - k_2 or p | 1 + k_1 k_2 makes S_p = p/(p-1) > 1, NOT < 1!). For generic p > p_r, S_p = p(p-2)/(p-1)^2 = 1 - 1/(p-1)^2 < 1, whose product over ALL p > p_r converges to prod_{p > p_r} (1 - 1/(p-1)^2) -> 1!
3. **Restricting n to a parity or congruence class:** Can we prove a HIGHER density (e.g. > 25.0%) on n == 0 (mod 2) or n == 0 (mod 6) and combine disjoint classes? Check! Since Q_r | k already kills ALL p <= p_r for ALL n mod Q_r, restricting n to any class mod Q_r leaves the local factor unchanged — confirm!
4. **Conclusion:** State the exact structural theorem: **25.0% (= 1/4)** is the exact sharp limit of ALL weighted Paley-Zygmund linear-form methods under BV + 1D Selberg! To break 25.0% requires either (a) beating Selberg's 4 = 2/theta (Chen switching / BFI / EH), or (b) moving beyond Paley-Zygmund (higher moments / parity-breaking).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown report for Project A109905 Wave 11 Agent 4:
**Can `g_2(M; A)` Be Sharpened Below `r^5` (Toward `r^{4.27}`), and What Is the Exact Constructive Frontier of Programme B?**
Compare our two bounds on g_2(M; A) (odd squarefree M, r = omega(M) >= 2, uniform in A in Z):
- Self-contained **Theorem J2-Brun** (zero black box!): g_2(M; A) <= K r^{11} (log r)^{14}  ==>  |Q_out| >> N^{1/11} / (log N)^{14/11}.
- Cited DHR beta-sieve **Theorem J2** (f_2(5) > 0, beta_2 ~ 4.2665): g_2(M; A) <= K r^5 (log r)^8  ==>  |Q_out| >> N^{1/5} / (log N)^{8/5}.
Investigate:
1. **Arbitrary s > beta_2:** If we take s = beta_2 + eps (e.g., s = 4.27, or any s > beta_2), does the DHR dimension-2 beta-sieve immediately give g_2(M; A) <= K_eps * r^{beta_2 + eps} (hence |Q_out| >> N^{1/beta_2 - eps} ~ N^{0.2343 - eps})? Check the exact log-power bookkeeping at s = 4.27 vs s = 5!
2. **Can Iwaniec's (1978) dimension-1 shifted-sieve trick (`g(M) << r^2 (log r)^2` at s = 2 = beta_1!) be adapted to dimension 2?**
   Recall Iwaniec (1978) beat r^{2+eps} by optimizing the shift/cutoff inside the Rosser-Iwaniec sieve (using a non-trivial upper bound on the remainder sum). Does an analogous dimension-2 result exist in the literature (e.g., Ford-Konyagin / Maynard / Heath-Brown / Diamond-Halberstam-Richert) giving g_2(M; A) << r^2 (log r)^C, OR is r^{beta_2 + o(1)} the true known sieve frontier? Be completely honest about what is proved vs conjectured!
3. **Note on known zeros N in {6, 30, 54}:** Explain rigorously why our Horn I-bis + J2 bounds are consistent with N = 6 (Q_in = {2, 3}), N = 30 (Q_in = {2, 3, 5}, Q_out = {7}), N = 54 (Q_in = {2, 3}, Q_ram = {5}, Q_out = {7, 11, 17}), and verify that |Q_in| + |Q_ram| = 2, 3, 3 <= (1 + 2/log_2 5) log_2 N + 1 in all three cases!
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for the **combinatorial heart of Theorem J2-Brun**!
Provide complete Lean 4 proofs for:
1. brun_binom_alternating_sum: for all m, K : Nat with 1 <= K and K <= m,
   ∑ j ∈ Finset.Icc K m, (-1 : ℤ) ^ (j - K) * (Nat.choose m j : ℤ) =
     (Nat.choose (m - 1) (K - 1) : ℤ).
   (Hint: Pascal's identity Nat.choose (n+1) (r+1) = Nat.choose n r + Nat.choose n (r+1) makes this a 3-line telescoping induction on m!)
2. brun_binom_alternating_le: for all m, K : Nat with 1 <= K and K <= m,
   (Nat.choose (m - 1) (K - 1) : ℤ) ≤ (Nat.choose m K : ℤ).
   (Immediate from Pascal's identity!)
3. brun_single_block_mobius_nonneg: for any finite type/set P and 1 <= K,
   0 ≤ ∑ T ∈ P.powerset.filter (fun T => K ≤ T.card), (-1 : ℤ) ^ (T.card - K).
   (Group by T.card = j and apply brun_binom_alternating_sum!)
4. brun_s0_bound_rational_b3: for any e_val : ℚ with (41 : ℚ) / 32 ≤ e_val,
   (2 * 3 - 1 : ℚ) + 2 / (e_val - 1) < 13.
5. interval_block_rem_abs_le: for L, d, rho, c : ℤ with 0 < d, 0 <= rho, 0 <= c, c <= rho,
   let m := L / d; let rem := L % d;
   |((m * rho + c : ℤ) : ℚ) - (rho : ℚ) * (L : ℚ) / (d : ℚ)| ≤ (rho : ℚ).
   (Exact Flag 2 remainder bound |r_d| <= rho(d) <= 2^{nu(d)}!)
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
        f"A109905-W11-A{idx}",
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
        "wave": 11,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
