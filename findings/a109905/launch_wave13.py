"""Launch Wave 13: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_013"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, sharp Markdown report for Project A109905 Wave 13 Agent 1:
**Final Closure of `Theorem J2-Brun` — Weighted Multi-Block `V(z_j)` Cancellation & Small-`r` Explicit Constant `K`.**
We now have **Lean-verified** in ProofGen (zero `sorry`, standard axioms only):
- `brun_binom_alternating_sum`, `brun_binom_alternating_le`, `brun_single_block_mobius_nonneg`
- `brun_multi_block_mobius_le` (full arbitrary-`J` multi-block Möbius inequality!)
- `brun_s0_bound_rational` (`s_0 <= 91/9 < 11`), `tau_eq_two_pow_card_primeFactors_of_squarefree`, `interval_block_rem_abs_le`.
Now close the last two quantitative pieces of `Theorem J2-Brun`:
1. Using W12 A1's inductive lemma `0 <= T_K(R) <= e_K(R) <= (sum_{q in R} p_q)^K / K!`, prove explicitly:
     `0 <= sum_{A in goodLt} w(A) * (X_j^{K(A)} / K(A)!) <= S_j^{T_j} / T_j!`,
   where `S_j = S_{j-1} + X_j` and `T_j = t_j + 1 = 2b + 2j` (0-indexed `j`).
   (Check the exact Cauchy-product step: `sum_{A in goodLt} w(A) X_j^{T_j - |A|} / (T_j - |A|)! <= sum_{m=0}^{t_{j-1}} e_m(P_{<j}) X_j^{T_j - m} / (T_j - m)! <= sum_{m=0}^{T_j} (S_{j-1}^m / m!) (X_j^{T_j - m} / (T_j - m)!) = (S_{j-1} + X_j)^{T_j} / T_j!`!)
2. Verify explicitly the finite cutoff `C_1` (say via Rosser-Schoenfeld / Mertens) and handle the small-`r` range `2 <= r <= r_0(C_1)` by simply observing `g_2(M; A) <= 2^r`? NO — by the elementary CRT bound `g_2(M; A) <= M` (not polynomial) OR simply taking `z = max(p_{r+1}, C_1)` so `r` small gives `g_2(M; A) <= K_0` (a single absolute constant `K_0 = g_2(P_{r_0}#; ...)` — WAIT, check `g_2(M; A)` for fixed `r <= r_0`: if `M` has `r <= r_0` arbitrary HUGE primes, `g_2(M; A) <= 3^r <= 3^{r_0}` by Kanold/pigeonhole — YES, `3^{r_0}` is a FINITE constant independent of `M`!!).
   OH! Verify that! For `r <= r_0`, `g_2(M; A) <= 3^{r_0}` is **completely uniform in `M` and `A`**! (Wait: check Kanold for `g_2` — for any `r` odd primes, in any interval of length `3^r`, does one integer always escape? By Brun/CRT/Jacobsthal? Actually for `r = 2`, `p=3, q=5`, `d^2 == A` kills at most 2 classes mod 3 and 2 mod 5, leaving 1 mod 3 and 3 mod 5 — check `g_2` bound for fixed `r` via pure inclusion-exclusion: for `r <= r_0`, `sum_{d | M} mu(d) rho(d)/d = prod_{q | M} (1 - rho(q)/q) >= prod_{q <= p_{r_0}} (1 - 2/q) = c(r_0) > 0`, and `R <= sum_{d | M} 2^{nu(d)} = 3^r <= 3^{r_0}`! So `L = 2 * 3^{r_0} / c(r_0)` forces `L V - R > 0` for **ALL** `M` with `omega(M) <= r_0`, NO matter how huge the primes of `M` are!!).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 13 Agent 2:
**Can `k(n-k)+1` Be Resolved on ANY Infinite Structured Family `n = f(t)` Unconditionally?**
Waves 1-12 proved:
- Global `liminf #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%` unconditionally.
- Zero known unconditional theorem proves `a(n) > 0` for ALL `n > 54`.
NOW ASK A CLASSIC NUMBER-THEORY QUESTION:
Can we prove `a(n) > 0` for ALL sufficiently large `n` inside some **thin infinite structured family** (beyond `{n prime}`, `{2n-3 prime}`, etc.)?
Specifically check:
1. **Highly composite / primorial family `n = P_r#`:** we know `a(6)=0, a(30)=0, a(210)=2377>0, a(2310)=41257>0`. Can we prove `a(P_r#) > 0` for ALL large `r`?
   Look at `k = P_{r-1}#`? No, `P_{P_r#}(1) = P_r#` is composite. What about `k = 6, 12, 18, ...`? By Bertrand/Linnik, the smallest prime `p == 1 (mod Q_s)` is `p << Q_s^L` (Linnik's theorem, `L = 5`, Xylouris 2011!).
   **HOLD ON — CHECK `k = Q_s` IN `P_n(k) = k n + 1 - k^2` WHEN `n = P_r#`!!**
   For `n = P_r#` and `k = Q_s` (`s < r`), `P_n(k) = Q_s (P_r# - Q_s) + 1 <= Q_s P_r#`.
   That's just one value per `s`, NOT enough for Linnik (`p` must be EXACTLY `P_n(k)`!).
2. **Smooth family `n = 2^a`:** `P_{2^a}(k) = k(2^a - k) + 1`. Can we prove `a(2^a) > 0` for all `a >= 1`? Check `k = 1`: `2^a` (composite for `a >= 2`); `k = 2`: `2^{a+1} - 3` (not always prime — e.g. `a=5`: 61 prime, `a=6`: 125 composite!).
3. **Factorial family `n = m!` or `n = m! + 1`:** `P_{m!+1}(1) = m! + 1` (not always prime).
4. **General theorem (linear-value obstruction):** Prove that for ANY family `n = f(t)` with `f(t) -> inf` such that no single `k = k(t)` makes `P_{f(t)}(k(t))` a prime-generating polynomial (note: **no polynomial** `P_{f(t)}(k(t))` is proved to take infinitely many prime values if degree >= 2!), proving `a(f(t)) > 0` for all large `t` requires either (i) `P_{f(t)}(k(t))` being linear (i.e. `k(t)` bounded and `f(t)` linear, still only primes in APs — not all `t`!), OR (ii) a **positive density** inside `f(t)`? Wait: **our `Theorem PD-1D-BV` already gives `>= 25.0%` density inside `n = c m + d` for any fixed `c >= 1`, `gcd(c, d)`!** Verify!
   Wait — **WHAT ABOUT `n = P_r#` via our survivor count `|S(P_r#)|` vs `P_r#`?** Note `P_r#` gives `2 <= r`, so `P_n(k)` has `k = Q_s m` covering `~1/log P_r#` of values. Can `a(P_r#) > 0` for ALL large `r` be proved unconditionally via **sieve (`P_2`)**? No, `P_2` ≠ prime!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, zero-handwaving audit report for Project A109905 Wave 13 Agent 3:
**Theorem PD-Effective: Exact Verification with `k = 2m`, `T = exp(c sqrt(log X))`, and `q_1' nmid m`!**
Recall Wave 12 Agent 3 caught that our `p*`-omission trick fails when `q_1' | Q_r`.
We immediately repaired it by setting **`r = 1, Q_1 = 2, k = 2m`** (`1 <= m <= M = floor((log X)^2 / 2)`):
- Let `T = exp(c_2 sqrt(log X))` (the standard effective Siegel-zero cutoff in Gallagher's 1967 / Davenport Ch. 28 / Iwaniec-Kowalski Thm 17.1 proof of Bombieri-Vinogradov!).
- By Page's theorem (1935, effective!), among ALL primitive real characters `chi mod q` with `q <= T`, there is **at most ONE** exceptional character `chi_1 mod q_1` with a real zero `beta_1 > 1 - c_0 / log T = 1 - (c_0/c_2) / sqrt(log X)`.
- Write `q_1 = 2^e * q_1'` (`e <= 3`, `q_1'` odd squarefree). Check: can `q_1' = 1` (i.e. `q_1 in {4, 8}`)? Those two L-functions have NO real zeros in `(0, 1)` at all (classical explicit/elementary check, or Dirichlet class number!). So if `chi_1` exists, **`q_1' >= 3`** and `q_1'` has at least one odd prime divisor **`p* >= 3`**.
- **Delete from `{1 <= m <= M}` every `m` divisible by `p*`**! Then for EVERY remaining `k_1 = 2m`, **`p* nmid k_1`**.
- **In the 1D Selberg sieve for `p = P_n(k_1) == 1 (mod k_1)`, omit the single odd prime `p*` from `P(z)`**!
  Then `p* nmid k_1 d` for ALL `d | P(z)`, hence **`q_1 nmid k_1 d` for ALL `d | P(z)`**!
- Now audit RUTHLESSLY:
  1. Does **effective Bombieri-Vinogradov** (excluding all moduli `q` divisible by `q_1`!) hold for `q <= X^{1/2}/(log X)^B` with saving `O_eff(X / (log X)^A)` (explicit constants and explicit `X_0`)?
     **CHECK!** In the large-sieve proof of BV (Davenport Ch. 28 / IK Thm 17.1), characters `chi mod q` with `q_1 nmid q` can never be induced by `chi_1 mod q_1`. What about primitive characters `chi mod q'` with **`T < q' <= X^{1/2}`**? They are handled **effectively** by the large sieve + zero-density / Vaughan's identity (with NO Siegel-zero input at all, because Siegel zeros only fail at `q' <= (log X)^A`!).
     **WAIT: IS `q' <= T` WITH `beta < 1 - c/sqrt(log X)` ENOUGH TO SAVE `(log X)^{-A}`?**
     Compute `X^{beta - 1} = X^{-c/sqrt(log X)} = exp(-c sqrt(log X)) <<_eff (log X)^{-A}` for EVERY `A > 0`! **YES!!**
  2. What happens to the **1st moment** when we enforce `p* nmid m` (for a single prime `p* >= 3`)?
     Even in the worst case `p* = 3`, we keep `2/3` of all `m` (and `S_3(2m)` drops from `7/6` to `1`), and `p*` omission in the 2nd moment costs at most `(p*-1)/(p*-2) <= 2`!
     Compute the resulting **explicit** effective lower density `c_eff` (both for `p* = 3` and for `p* >= 5`)!
  3. State honestly if ANY step in effective BV (excluding multiples of `q_1`) requires checking a published theorem number (e.g. Bombieri 1974, Iwaniec-Kowalski, or Elliott-Halberstam 1970).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown synthesis report for Project A109905 Wave 13 Agent 4:
**Exact Audit of the Unresolved Programme A / Programme B Dichotomy & Research Direction After 13 Waves.**
Step back and synthesize objectively across ALL 13 waves (126 verified Lean 4 theorems + full prose proofs):
1. **Complete scoreboard of proved vs open claims (strict epistemic tiers):**
   - `VERIFIED` (Lean 4 v4.36.0, std axioms only, zero `sorry`): list the strongest pillars (`Statement`, `Theorem C`, `Horn I + I-bis`, `Exact S(n)`, `K-splitting`, `Paley-Zygmund`, `linear_form_elim`, `brun_multi_block_mobius_le`).
   - `PROVED` (prose + Lean backbones): `Theorem PD-1D-BV` (`25.0%` global, sharp BV+PZ ceiling), `Theorem J2-Brun` (`r^{11}(log r)^{14}`, zero black box), `Theorem J2` (cited DHR `r^5(log r)^8`), CRT entropy barrier.
   - `CANDIDATE` / `CITATION_GAP`: `Theorem PD-Effective` (Page zero exclusion), Chen `7.8342 C_2` (`25.5%`), Wu `6.8325 C_2` (`29.27%`).
   - `REFUTED`: list the key closed dead ends.
2. **Brutally honest assessment of resolving OEIS A109905 unconditionally:**
   - Why can't **current** analytic number theory prove `noAdditionalZeros` (Outcome B)? (Exact uniform quadratic-prime / parity barrier in `D = N^2 + 4`.)
   - Why hasn't **any** algebraic construction produced an additional zero `N > 10^9` (Outcome A)? (Exact Horn I-bis + J2 + CRT entropy barrier `∏_{q≤N/2}(1-2/q) ≍ (log N)^{-2}`.)
3. **Name the SINGLE highest-leverage remaining theorem in BOTH directions** (with Discovery Class 1-5 and Problem Difficulty 1-5) that would genuinely break new ground inside ProofGen (publishable quality!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. brun_weighted_single_block_bounds (W12 A1's 15-line inductive lemma — monumental Lean 4 building block for `Theorem J2-Brun`!):
   For any finite set `R : Finset α`, weights `p : α → ℚ` with `∀ q ∈ R, 0 ≤ p q ∧ p q ≤ 1`, and `K : ℕ`, define:
     `T R K := ∑ B ∈ R.powerset.filter (fun B => K ≤ B.card), (-1 : ℚ) ^ (B.card - K) * ∏ q ∈ B, p q`
     `e R K := ∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q`
   Prove: `0 ≤ T R K ∧ T R K ≤ e R K`!
   (Use W12 A1's exact recursion on `insert r R'`: `T (insert r R') (K+1) = T R' (K+1) + p r * T R' K` and `e (insert r R') (K+1) = e R' (K+1) + p r * e R' K`!)
2. brun_esym_le_pow_div_fact: for any finite set `R : Finset α` and `p : α → ℚ` with `∀ q ∈ R, 0 ≤ p q`, and any `K : ℕ`:
   `(Nat.factorial K : ℚ) * (∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q) ≤ (∑ q ∈ R, p q) ^ K`.
3. effective_small_r_bound_ineq: for `r0 : ℕ`, `c : ℚ` with `0 < c`, and `L : ℚ` with `2 * (3 ^ r0 : ℚ) / c ≤ L`,
   `(1 / 2) * L * c ≥ (3 ^ r0 : ℚ)`.
4. pow_order_two_three_five_mod_thirteen: for any `b c : ℕ`,
   `(2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 9 ^ b * (12 : ℕ) ^ c + 4 [MOD 13]`.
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
        f"A109905-W13-A{idx}",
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
        "wave": 13,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
