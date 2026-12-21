"""Launch Wave 22: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_022"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous algebraic number theory report for Project A109905 Wave 22 Agent 1:
**Exact Congruence Characterization of `q in Q_ram(N)` and Generalization Beyond `2 * 3^{2t+1}`.**
Recall: `q in Q_ram(N)` iff `q` is an odd prime dividing `N^2 + 4` (which requires `q == 1 (mod 4)` and `N == +/- r_q (mod q)` where `r_q^2 == -4 (mod q)`).
1. **Exact membership for `q in {5, 13, 17, 29, 37}`:**
   Give the exact residue pairs `N mod q in {+/- r_q}` (`5: {1,4}`, `13: {3,10}`, `17: {2,15}`, `29: {12,17}`, `37: {12,25}` — verify every single square `r_q^2 + 4 == 0 mod q`!).
2. **Analyze `N = 2 * 3^b * 7^c` (primes `p == 3 mod 4`) and `N = 2 * prod p_i^{a_i}`:**
   Prove that for any `q == 1 (mod 4)` with `q notin Q_in(N)`, `q in Q_ram(2 * 3^b * 7^c)` defines a periodic congruence condition on `(b mod ord_q(3), c mod ord_q(7))`.
   Verify for `q = 5`: `2 * 3^b * 7^c == +/- 1 (mod 5) <==> 3^b * 2^c == +/- 3 (mod 5) <==> 3^{b+1} * 2^c == +/- 1 (mod 5)` — since `2 == -3 (mod 5)`, simplify to exact parity of `b + c`! (`b + c` odd!)
   Check at `(b, c) = (1, 0)` (`N = 54`): `b + c = 1` odd -> `5 in Q_ram(54)`! Check `(b, c) = (0, 1)` (`N = 14`): `14^2+4 = 200`, `5 | 200`!
3. **Explain the structural obstruction for `P_r#`:** For any `r >= 3`, `5 | P_r#`, so `5 in Q_in(P_r#)` (and `13, 17, ... in Q_in` once `p_r >= q`), meaning no small prime can be in `Q_ram(P_r#)`. Contrast with the Wave 21 Zsigmondy bound `|Q_ram(2 * p^{2t+1})| >= tau(2t+1)`.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorously corrected Programme B report for Project A109905 Wave 22 Agent 2:
**True Optimal Covering Family Theorem (Minimizing Survivors, NOT Maximizing!).**
CRITICAL SIGN NOTE: For Programme B (`a(N) = 0`), we want to **COVER** all `k` in `S(N)`, so a **SMALLER** survival factor `(remaining / total)` is **BETTER**! (An earlier report inverted this sign.)
1. **Prove the exact strict per-prime covering inequality for every odd prime `q >= 5`:**
   - `Q_in` (`q | N`): removes 2 classes mod `q`, survival factor `s_in(q) = 1 - 2/q`.
   - `Q_out` (split vs inert, 50/50 geometric mean): `s_out_geom(q) = sqrt(1 - 2/q)`.
   - `Q_ram` (`q | N^2 + 4`, `q == 1 mod 4` only): removes 1 class mod `q`, survival factor `s_ram(q) = 1 - 1/q`.
   - `Q_out` (inert): `s_inert(q) = 1`.
   Prove cleanly that `1 - 2/q < sqrt(1 - 2/q) < 1 - 1/q < 1`, AND prove `(1 - 2/q) < (1 - 1/q)^2` (so in log-survival per bit of modulus, `Q_in` beats `Q_ram` by **strictly more than a factor of 2** for every odd prime `q >= 5`!).
2. **Prove the squarefree optimality lemma:** For any positive integer `N` and any fixed set `Q_in` of prime divisors of `N`, replacing `N` by its radical `rad(N) = prod_{p in Q_in} p` strictly shrinks `N` (and `|S(N)|`) while keeping the EXACT same `Q_in` survivor fraction `(1/2) * prod_{p in Q_in, p>=3} (1 - 2/p)` (Wait: check `2 | N` vs `4 | N`! `survFactor` doubles per extra factor of `p`, so `|S(rad(N))|` shrinks by `N / rad(N)`, while the covering primes needed are determined by `Q_in`! Note `N = 54 = 2*3^3` works only because `Q_ram = {5}` and `Q_out = {7, 11, 17}` happen to hit all 4 survivors of `54`, whereas `rad(54) = 6` has 0 survivors!).
3. **State honestly what this proves:** Asymptotically, no mixed CRT forcing of `Q_ram` primes beats extending `P_r#` to `P_s#` of comparable size `N`. Still, for a fixed finite `N`, accidental hits from `Q_out` and `Q_ram` are NOT ruled out, so this is a heuristic dominance theorem, not a disproof of `conjecture`.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp analytic number theory report for Project A109905 Wave 22 Agent 3:
**Mechanism of the `|a|`-Dependence in BFI (1986) Theorem 10 and Modern `theta > 1/2` Improvements.**
Recall our exact pair-elimination congruence:
`k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2)` with `k_1, k_2 <= (log X)^2`, `|b| = |(k_1 - k_2)(1 + k_1 k_2)| <= (log X)^6`, and `a = -(k_2^{-1}) b (mod q)`.
1. **Explain the exact mechanism of `a`-dependence in the dispersion method (Bombieri–Friedlander–Iwaniec 1986, Acta Math.):**
   In BFI Theorem 10, the error term controls `sum_{q <= Q} lambda_q (pi(x; q, a) - pi(x)/phi(q))` for `Q = x^{4/7 - eps}` and a fixed nonzero integer `a`. Where exactly does `|a|` enter the Kloosterman-sum / Weil / Deshouillers–Iwaniec dispersion estimates? Distinguish carefully between:
   - `a` fixed (as stated in BFI 1986 Thm 10),
   - `a` fixed *independent* of `q`, growing slowly (`|a| <= (log x)^C`),
   - `a = a(q) = -k_2^{-1} b mod q` where `a` **depends on `q`** (note: in our problem, **`b` is independent of `q`**, and `k_2` is independent of `q` — the congruence is **`k_2 p == -b (mod q)`**, NOT `p == a_0 (mod q)` with arbitrary `a_0`!! Check whether BFI handles `c p == -b (mod q)` with fixed small `c = k_2, b`!).
2. **State honestly what is proved vs `CITATION_GAP`:** Check whether replacing `a = -k_2^{-1} b mod q` by the fixed-integer congruence `k_2 p == -b (mod q)` changes the dispersion analysis (it multiplies the residue inside the exponential `e(a m / q)` by `k_2^{-1}`, or shifts to `m`!). Identify clearly whether `28.57%` (`4/7`) and `29.27%` (Wu 2004) remain `CITATION_GAP` until the exact source paper (BFI 1986 / Fouvry 1987 / Maynard 2020) is checked line-by-line!
3. **Also note clearly:** Any positive-density bound `< 1` leaves Outcome B (`100%`) open.
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write an exciting, completely rigorous analytic/sieve number theory report for Project A109905 Wave 22 Agent 4:
**Uniform-in-`N` Almost-Prime (`P_r`) Theorem for `P_N(k) = k(N - k) + 1` on `1 <= k <= floor(N/2)`!**
For any large `N`, consider the set `A_N = {P_N(k) : 1 <= k <= floor(N/2)}`.
- Size of elements: `M = max_{k} P_N(k) <= N^2 / 4 + 1` (so `log M = 2 log N + O(1)`).
- Cardinality of sequence: `|A_N| = floor(N/2) = L` (so `log L = log N - log 2`).
- Congruence count: for any squarefree `d` with `gcd(d, 2) = 1`, `#{k in [1, L] : d | P_N(k)} = (rho_N(d)/d) L + r_d`, where `|r_d| <= rho_N(d) <= 2^{omega(d)}`, and `rho_N(p) = 1 + chi_{N^2+4}(p)` for odd `p`.
- Level of distribution in `L`: for **ANY** `D = L^{1 - eps} = N^{1 - eps}`, the remainder sum satisfies
  `sum_{d <= D, d sqfree} |r_d| <= sum_{d <= D} 2^{omega(d)} << D log D << L^{1 - eps/2}`!
  Notice this is **completely elementary and 100% UNIFORM in `N`** (zero Bombieri–Vinogradov, zero character sums needed for the remainder!).
1. **Compute the exact sieve ratio `u = log M / log D`:** Since `M ~ N^2 / 4` and `D = N^{1 - eps}`, `u = 2 + 2 eps / (1 - eps) = 2 + O(eps)`.
2. **Apply Richert's (1969) / Halberstam–Richert (Theorem 9.1 / 9.7) weighted sieve (linear sieve `kappa = 1`):**
   With level `D = M^{alpha}` where `alpha = 1/2 - eps`, Richert's weighted sieve yields `P_r` whenever `r > 1/alpha - 1`? Wait — check the exact formula in Halberstam–Richert Ch. 9 (`g = deg(F) = 2`, `alpha = 1/2 - eps` gives `u = 2 + O(eps)`): for `u = 2` (linear sieve, `M = X^2, D = X^{1-eps}`), **does Richert's weighted sieve give `P_3` or `P_2`?** (Recall: `n^2 + 1` has `M = X^2, D = X^{1-eps}` and Richert 1969 proves `P_3` unconditionally, while Iwaniec 1978 needed his bilinear/half-dimensional sieve trick to reach `P_2`!! CHECK the exact constant `Lambda_r` in Halberstam–Richert Thm 9.7 for `g = 2`: `r = 2` requires `u < 2.139`? No, for `alpha = 1/2` (`theta = 1/2` in `X`), `n^2 + 1` gives `P_3` with Richert 1969 and `P_2` with Iwaniec 1978!).
3. **CRITICAL UNIFORMITY CHECK — Siegel Zeros of `L(s, chi_{N^2+4})`!!**
   The main term is proportional to `L * prod_{p < z} (1 - rho_N(p)/p)`. Because `rho_N(p) = 1 + chi_D(p)` depends on `N`, the Euler product is `≍ 1 / (L(1, chi_D) * log z)` (WAIT: check the sign! `prod_{p < z} (1 - (1+chi_D(p))/p) ~ c / (log z * L(1, chi_D))` — so by Siegel's theorem `L(1, chi_D) << (log D)`, wait: by `Pólya-Vinogradov`, `L(1, chi_D) << log D`, so `1/L(1, chi_D) >> 1/log N` — **NO Siegel-zero issue for the LOWER bound on `1/L(1, chi_D)`!!** Wait — what about the **UPPER** bound on `prod` in the error term `V(z)`? We need `V(z) >> 1 / (log N)^2` which is **totally elementary and effective**, AND we need `sum_{p < z} rho_N(p)/p` vs `sum_{p < z} 1/p` (`kappa = 1` vs `kappa = 2`!). **Check `sum_{p < z} chi_D(p)/p` carefully!** That depends on `L(1, chi_D)` from BELOW (`1/L(1, chi_D) <<_eps D^eps`) which is fine? Actually for the **sieve dimension `kappa = 1`**, `prod_{w <= p < z} (1 - rho_N(p)/p)^{-1} <= (log z / log w) * K` needs `prod_{w <= p < z} (1 - chi_D(p)/p)^{-1} <= K`!)
   Audit this with 100% honesty and give the exact verdict on whether **`P_3` (or `P_2`) holds uniformly for ALL large `N` unconditionally!**
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Lean 4 formalization & adversarial audit report for Project A109905 Wave 22 Agent 5:
**Blueprints for Three Clean Lean 4 Theorems + Threshold Audit (`survFactor <= 23` verified -> `B = 24`).**
Currently `ProofGen.A109905` has **174** audited theorems (zero `sorry`, zero `native_decide`, std axioms only), including `no_zero_with_card_S_lt_twelve` (`12 <= |S(n)|`) and `brun_block_ratio_lt_one_at_quarter`.
1. **`omega_N_minimal_unit_int`**: pure `ℤ` formalization of Wave 21 A4's fundamental-unit theorem for `O_N = ℤ[ω_N]`:
   for all `N : ℕ`, `1 ≤ N`, and `u v : ℤ` with `0 < u`, `1 ≤ v`, `u^2 - (N^2 + 4) * v^2 = 4 ∨ u^2 - (N^2 + 4) * v^2 = -4`:
   if `v = 1` then `(N = 1 ∧ u = 3) ∨ (u = N ∧ u^2 - (N^2 + 4) * v^2 = -4)`.
   Give a complete, zero-`sorry` Lean 4 proof (case split `N = 1, 2, 3` by `nlinarith`/`omega`, and `N ≥ 4` via `N^2 < N^2 + 8 < (N + 1)^2`!).
2. **`covering_per_prime_ordering`**: for every real `q : ℝ` with `5 ≤ q`,
   `1 - 2 / q < Real.sqrt (1 - 2 / q) ∧ Real.sqrt (1 - 2 / q) < 1 - 1 / q ∧ 1 - 1 / q < 1 ∧ 1 - 2 / q < (1 - 1 / q) ^ 2`.
   Give a clean, zero-`sorry` Lean 4 proof (check `0 < 1 - 2 / q < 1` so `x < √x`, and `√(1 - 2/q) < 1 - 1/q` by squaring!).
3. **`cyclotomic_two_mul_odd_eq`**: over `ℤ` (using Mathlib's `Polynomial.X_pow_sub_one_eq_prod_cyclotomic` or exact `Finset.prod`), sketch the exact hypotheses and proof of `x ^ (2 * m) + 1 = ∏ d ∈ m.divisors, (Polynomial.cyclotomic (4 * d) ℤ).eval x` for odd `m : ℕ` (`1 ≤ m`) and any `x : ℤ`. Flag any subtle Mathlib edge case (e.g., `x = 1` makes `x^(2m) - 1 = 0`, so prove it as a polynomial identity in `ℤ[X]` first, then evaluate at `x`!).
4. Note cleanly that `B = 24` is the FIRST `survFactor` threshold where `n_max` jumps from `210` to `240` (verify `240 = 2^4 * 3 * 5 -> survFactor 240 = 8 * 1 * 3 = 24`).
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
        f"A109905-W22-A{idx}",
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
        "wave": 22,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
