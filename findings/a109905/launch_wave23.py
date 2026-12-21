"""Launch Wave 23: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_023"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous algebraic report for Project A109905 Wave 23 Agent 1:
**Exact Radical-Lifting Identity for `survFactor` and `|S(N)|` (Fixing W22 A2's `|S(54)|` Typo).**
Recall: `survFactor n = (if 2 | n then 2^(v_2(n)-1) else 1) * prod_{p | n, p odd} p^(v_p(n)-1) * (p - 2)`.
And `|S(n)| = (survFactor n - 1 + 1_{4 | n}) / 2` for all `n >= 2` (Lean-verified!).
1. **Prove the exact multiplicativity-on-support lemma:** For any `m, n >= 1` such that every prime factor of `m` divides `n`, prove:
   `survFactor (m * n) = m * survFactor n`.
   In particular, for every `n >= 1`, writing `rad(n) = prod_{p | n} p` and `q = n / rad(n)`:
   `survFactor n = q * survFactor (rad n)`.
   Check `n = 54 = 9 * 6`: `survFactor 54 = 9 * survFactor 6 = 9 * 1 = 9`.
   Check `n = 240 = 8 * 30`: `survFactor 240 = 8 * survFactor 30 = 8 * 3 = 24`.
2. **Derive the exact `|S(n)|` lifting formula (all 3 parity cases!):**
   - Case 1 (`2 | rad(n)` and `4 ∤ n`, so `q` is odd): `|S(n)| = q * |S(rad n)| + (q - 1) / 2`. (Check `54`: `9 * 0 + (9 - 1)/2 = 4`!)
   - Case 2 (`4 | n`, so `q` is even): `|S(n)| = q * |S(rad n)| + q / 2`. (Check `240`: `rad(240)=30`, `|S(30)|=1`, `q=8`, `|S(240)| = 8*1 + 4 = 12`! Check `240` directly: `survFactor 240 = 24`, `24/2 = 12`!)
   - Case 3 (`n` odd): `|S(n)| = q * |S(rad n)| + (q - 1) / 2`.
   Verify that `n` non-squarefree (`q >= 2`) ALWAYS satisfies `|S(n)| > |S(rad n)|`!
3. **Implication for Programme B:** If `n` is a zero of `A109905`, must `rad(n)` be a zero? NO (`rad(54) = 6` happens to be, `rad(30) = 30`), because extra prime powers multiply the classes to cover without changing the mod-`rad(n)` survivors — wait, check `q = 2`! Adding a factor of `2` creates *new* residues mod `2 * rad(n)` that weren't in `S(rad n)`! Explain cleanly why `|S(n)| = (n / rad n) * |S(rad n)|` holds for *densities* / `survFactor`, NOT for `|S|` itself.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest Programme B report for Project A109905 Wave 23 Agent 2:
**Best Purely Theoretical (Zero-Brute-Force) Lower Bound on an Additional Zero `N` of A109905.**
We have machine-verified in Lean 4 (zero `sorry`, std axioms):
- `no_zero_with_card_S_lt_twelve`: `∀ N > 0, a N = 0 → N ∉ {1, 6, 30, 54} → 24 ≤ survFactor N ∧ 12 ≤ |S(N)|`.
- `primorial_horn_one_bis`: `2^{|Q_in|} · 5^{|Q_ram|} ≤ N (N^2 + 4)`.
- `Q_out_prime_ge_seven`: every prime in `Q_out(N)` is `≥ 7`.
- `surv_zero_small`: `{1, 2, 3, 6}` are the only `n` with `|S(n)| = 0`.
1. **Compute the exact purely theoretical lower bound on `N`** from `24 ≤ survFactor N` alone! (Wait: check `N = 2^5 * 3 = 96` (`sf = 16`), `N = 2^4 * 3 * 5 = 240` (`sf = 24`), `N = 25` (`sf = 15`), `N = 49` (`sf = 35`), **`N = 29` (`sf = 27`!)** — OH!! For `N = 29` (prime!), `survFactor 29 = 27 >= 24`, so `24 <= survFactor N` ALONE only implies `N >= 29` (or `N >= 24`? Check `24 <= survFactor N` -> `N >= 26`, wait `N = 25` has `sf = 15 < 24`, `N = 26` has `sf = 11 < 24`, `N = 27` has `sf = 9 < 24`, `N = 28` has `sf = 10 < 24`, **`N = 29` has `sf = 27 >= 24`!**)).
2. **Add the `Q_out` / `P_N(k)` size constraint (`N` even, `|S(N)| >= 12`):**
   If `N` is even and `a(N) = 0`, every `k in S(N)` has `P_N(k)` divisible by some prime `q <= N/2` (from `a_eq_zero_iff_forall_exists_prime_dvd_le`, actually `q <= sqrt(P_N(k)) <= N/2 + 1`, with `q >= 7` if `q in Q_out`, `q >= 5` if `q in Q_ram`!).
   Can we prove `N >= 100` or `N >= 240` purely from `Q_in ∪ Q_ram` covering + `12 <= |S(N)|` without exhaustive search? Note honestly that **even `N` with `a(N) = 0` starts at `N >= 32` (`sf=16`) / `N >= 48` (`sf=8`) / `N >= 56` (`sf=20`) — wait: `N = 64` has `sf = 32 >= 24`, `N = 58 = 2*29` has `sf = 27 >= 24`!**
   Compare honestly:
   - Purely theoretical Lean-verified bound from `survFactor >= 24`: **`N >= 29`** (and **`N >= 58`** for even `N`, or check `N = 32, 34, 36, ...`!).
   - Cited computational OEIS bound: `N > 10^9` (`CITED_COMPUTATIONAL`).
3. **Explain clearly what separates a purely theoretical `N >= 10^k` bound from `N > 10^9`:** Why does `survFactor >= B` grow exponentially slower than `N` (because primes `p` give `survFactor p = p - 2 ~ p`, while `P_r#` has `survFactor(P_r#) ~ N / (loglog N)^2`!)?
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **rigorous, gap-free** analytic/sieve number theory report for Project A109905 Wave 23 Agent 3:
**Fixing W22 A4's Pólya–Vinogradov Gap: Unconditional Uniform-in-`N` `P_r` Theorem for `P_N(k) = k(N - k) + 1` on `1 <= k <= floor(N/2)`.**
CRITICAL AUDIT FIX: W22 Agent 4 claimed `P_3` holds uniformly in `N` using Pólya–Vinogradov to bound `sum_{w <= p < z} chi_{N^2+4}(p)/p = O(1)`. That is **FALSE** because `D_N = N^2 + 4` has `sqrt(D_N) ≈ N ≫ z = N^{1/2 - eps}`! CRT can even force `chi_{N^2+4}(p) = +1` for ALL primes `p <= c log N`!
Now solve this honestly and rigorously:
1. **Route A — Zero-Character-Sum `kappa = 2` Sieve (`rho_N(p) <= 2`):**
   For ALL `N >= 2` and ALL odd primes `p`, `rho_N(p) <= 2` (and `rho_N(2) <= 1`).
   Hence `Omega_2(2, L)` holds **100% unconditionally and uniformly in `N`** with an absolute constant `L = O(1)` — ZERO character sums, ZERO Siegel zeros, ZERO `p | N` loss!
   With `L_seq = floor(N/2)`, `M = N^2 / 4 + 1`, and elementary level `D = N^{1 - eps}` (`sum_{d <= D} |r_d| <= sum_{d <= D} 2^{omega(d)} << D log D`):
   - Compute the exact sieve ratio `u = log M / log D = 2 + O(eps)`.
   - Take `z = D^{1/s}` with `s = 5 > beta_2 ≈ 4.2665` (so the `kappa = 2` lower-bound sieve `f_2(5) > 0` is strictly positive!).
   - With NO weights, `z = N^{(1-eps)/5}` gives `Omega(P_N(k)) <= floor(log M / log z) = floor(10/(1-eps)) = 10` (`P_{10}`!).
   - **NOW apply Richert's logarithmic weights** `w_k = 1 - (1/lambda) sum_{z <= p < y, p | P_N(k)} (1 - log p / log y)` with `y = N^{alpha}` (check valid range of `alpha` — e.g. `y = D^{1/2}` or `y = D` using `sum_{d <= D} 2^{omega(d)}`!). Compute the **exact smallest integer `r`** achievable unconditionally and uniformly in `N` with `kappa = 2`! (`P_7`? `P_8`? `P_6`? Check the exact integral `int_{1/s}^{alpha} (1 - t/alpha) (2/t) dt` and upper-bound `S(A_p, z)` for `z <= p < y` where `s' = log(D/p) / log z`!)
2. **Route B — Can `kappa = 1` Be Rescued Uniformly in `N`?**
   Explain rigorously whether ANY unconditional theorem (Burgess, quadratic large sieve, Landau–Page, Siegel) prevents `prod_{p < N^{1/2}} (1 - rho_N(p)/p)` from behaving like `kappa = 2` (`1 / (log N)^2`) for a sparse sequence of adversarial `N`, and what `P_r` that gives.
3. **Verdict:** State the exact **unconditional, uniform-in-`N` `P_r`** theorem proved by Route A (zero gaps!), noting cleanly whether `P_r` can be pushed lower and clearly flagging any cited `f_2(s), F_2(s)` values.
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp structural/global report for Project A109905 Wave 23 Agent 4:
**Semiprime Anatomy of Known Zeros `{30, 54}` and `P_2`-Forcing Obstructions on `Q_out(N)`.**
Look at ALL survivors `k in S(N)` for the known positive zeros:
- `N = 6`: `S(6) = ∅`.
- `N = 30`: `S(30) = {12}`, `P_30(12) = 217 = 7 * 31` (`Omega = 2`, **`P_2`!**).
- `N = 54`: `S(54) = {6, 12, 18, 24}`:
  - `P_54(6) = 289 = 17^2` (`Omega = 2`, **`P_2`!**)
  - `P_54(12) = 505 = 5 * 101` (`Omega = 2`, **`P_2`!**)
  - `P_54(18) = 649 = 11 * 59` (`Omega = 2`, **`P_2`!**)
  - `P_54(24) = 721 = 7 * 103` (`Omega = 2`, **`P_2`!**)
Notice EVERY survivor value in `N = 30` and `N = 54` is a **`P_2`** with smallest prime factor `p_1 <= sqrt(P_N(k)) <= N/2 + 1`!
1. **Prove the exact `P_2`-divisor bound:** If `P_N(k)` is composite (`a(N) = 0`), its smallest prime factor satisfies `p_1 <= floor(sqrt(k(N-k) + 1)) <= floor(sqrt(N^2/4 + 1)) = floor(N/2)` (for `N >= 4` even — check `N = 4`: `sqrt(5) = 2 = 4/2`; for `N = 6`: `sqrt(10) = 3 = 6/2`; verify for ALL even `N >= 4` that `(N/2)^2 < N^2/4 + 1 < (N/2 + 1)^2`!!).
   Hence for every even `N >= 4` with `a(N) = 0`, EVERY `k in S(N)` is covered by a **split or ramified prime `q <= N/2`** (`q >= 5` if ramified, `q >= 7` if in `Q_out(N)`!).
2. **Sharp `P_2` counting question:** Suppose `N` has `a(N) = 0` AND a survivor `k in S(N)` is a `P_2`: `P_N(k) = p_1 p_2` with `p_1 <= N/2 < p_2` (or `p_1 <= p_2 <= N/2`).
   Observe `p_2 = P_N(k) / p_1`: for `N = 54`, the cofactor `p_2` is `{101, 59, 103} > N/2 = 27`, so those `p_2` hit NO other survivor in `S(54)` (`p_2 > N/2` can hit at most `1` value in `[1, N/2]`!).
   Prove the exact **uniqueness lemma**: if a prime `q > N/2` divides `P_N(k)` for `k in [1, floor(N/2)]`, then `q` divides `P_N(k')` for **NO other** `k' in [1, floor(N/2)]` (check: `q | (k - k')(N - k - k')`, and `0 < |k - k'| < N/2 < q` and `0 < N - k - k' < N` — **WAIT: `N - k - k'` CAN be `> N/2` up to `N - 3`, so `q` in `(N/2, N - 3]` CAN hit a second `k'`!!** Only **`q >= N`** guarantees uniqueness! Check that carefully and state the exact bound `q >= N` vs `q > N/2`!).
3. **Explain clearly what `q <= N/2` vs `q > N/2` tells us about the `Q_out` covering budget of any hypothetical zero `N > 10^9`.**
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Lean 4 formalization & adversarial audit report for Project A109905 Wave 23 Agent 5:
**Blueprints for Three Clean Lean 4 Theorems (`survFactor_mul_of_dvd_rad`, `smallest_prime_factor_le_half`, `card_dvd_P_le_one_of_ge_n`).**
Currently `ProofGen.A109905` has **178** audited theorems (zero `sorry`, zero `native_decide`, zero long-line warnings, std axioms only).
1. **`survFactor_mul_of_dvd_rad`**: for any `m n : ℕ`, `1 ≤ m`, `1 ≤ n`, `(∀ p ∈ m.primeFactors, p ∣ n)`, prove:
   `survFactor (m * n) = m * survFactor n`.
   Strategy: `(m * n).primeFactors = n.primeFactors`, `2 ∣ m * n ↔ 2 ∣ n`, and for every `p ∈ n.primeFactors`, `(m * n).factorization p = m.factorization p + n.factorization p` (with `n.factorization p ≥ 1` so `(a + b) - 1 = a + (b - 1)`!). Pull out `∏ p, p ^ m.factorization p = m`!
   Give a clean, zero-`sorry` Lean 4 proof outline with exact Mathlib v4.36.0 lemmas.
2. **`smallest_prime_factor_le_half`**: for any even `N ≥ 4` and `k ∈ [1, N/2]`, if `¬ (P N k).Prime` and `2 ≤ P N k`, then `(P N k).minFac ≤ N / 2`.
   Check the exact inequality: `((P N k).minFac)^2 ≤ P N k = k*(N-k)+1 ≤ (N/2)^2 + 1 < (N/2 + 1)^2`, hence `minFac ≤ N/2`! (Check `N = 4`: `(N/2)^2 + 1 = 5 < 9 = 3^2`, so `minFac ≤ 2`! Check `N = 2`: `k = 1`, `P 2 1 = 2`, prime.)
3. **`card_dvd_P_le_one_of_ge_n`** (or check if `card_dvd_P_le_two_of_gt_half` already exists in `Divisibility.lean`!): for any prime `q ≥ N` and `k₁, k₂ ∈ [1, N/2]`, if `q ∣ P N k₁` and `q ∣ P N k₂`, then `k₁ = k₂`!
   Check the exact proof: `q ∣ P N k₁ - P N k₂` (in `ℤ`), where `P N k₁ - P N k₂ = (k₁ - k₂) * (N - k₁ - k₂)`. Both `|k₁ - k₂| < N/2 < q` and `0 < N - k₁ - k₂ < N ≤ q` (assuming `k₁ ≠ k₂`), contradiction with `q.Prime`!
   (Check edge case `k₁ = k₂ = N/2`: ruled out by `k₁ ≠ k₂`, so `k₁ + k₂ ≤ N/2 + (N/2 - 1) = N - 1`, hence `N - k₁ - k₂ ≥ 1` and `≤ N - 3 < N`!)
End with a 3-line summary.""",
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
        f"A109905-W23-A{idx}",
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
        "wave": 23,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
