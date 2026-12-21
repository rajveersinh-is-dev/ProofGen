"""Launch Wave 28: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_028"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 28 Agent 1:
**Specializing `gcd_P_shift_dvd` to `6 | N` (`N = 6t`) and `P_r#`: Distance-`6r` Coprimality & Prime-Repetition Graphs.**
Recall our **Lean-verified** Wave 27 theorem `gcd_P_shift_dvd`:
`gcd(P_N(k), P_N(k + d)) | d^2 * (N^2 + 4 - d^2)` in `Z` (and `coprime_P_add_two_of_coprime_n`!).
1. For `N = 6t` and consecutive survivors `6j, 6(j+1) in S(6t)`, prove cleanly:
   `gcd(P_{6t}(6j), P_{6t}(6(j+1))) | 9 t^2 - 8` (and for `d = 6r`: `gcd | r^2 * (9 t^2 + 1 - 9 r^2)` once `2, 3` and `gcd(r, t)` factors are stripped!).
   Check `t = 9` (`N = 54`): `9*81 - 8 = 721` (WAIT: `P_{54}(24) = 721 = 7 * 103`!! `gcd(289, 505) = 1`, `gcd(505, 649) = 1`, `gcd(649, 721) = 1` — and `721` itself happens to equal `9*9^2 - 8`!).
   Check `N = 30` (`t = 5`): `9*25 - 8 = 217 = P_{30}(12)`!! **WHOA, STOP! CHECK `9 t^2 - 8 = P_{6t}(6*(t/2))`?!** No: `P_{6t}(6j) = 36 j(t - j) + 1`, so at `j = (t-1)/2` (`t` odd): `36 * (t^2 - 1)/4 + 1 = 9 t^2 - 8`!!
   **OH, MY GOD!!** For every odd `t`, `9 t^2 - 8 = P_{6t}(3(t - 1))` (the **maximum** value of `P_{6t}(6j)`!!)!
   So for `N = 6t` (`t` odd), **`gcd(P_{6t}(6j), P_{6t}(6(j+1))) | P_{6t}(3(t - 1))`** — and specifically **`j = (t-1)/2` gives `P_{6t}(6j) = P_{6t}(6(j+1)) = 9 t^2 - 8`** by symmetry `k <-> N - k`!!
2. Generalize that exact symmetry insight to ALL `d = 6r` (`6 | N`): when is `gcd(P_{6t}(6j), P_{6t}(6(j+r)))` maximal (equal to a value of `P_{6t}` itself)?
3. Derive a clean corollary bounding the number of distinct pairs `(j, j+1)` in `S(6t)` that a prime `q` can hit (either `q | 9 t^2 - 8` — at most `O(log t)` primes! — or `q` hits NO consecutive pair of `S(6t)`!).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 28 Agent 2:
**New Structural Restriction on `Q_out(N)`: Combining `coprime_P_add_two_of_coprime_n` and `gcd_P_shift_dvd` With `P_6`.**
For any sufficiently large `N` with `a(N) = 0`:
- For `d = 1`: `gcd(P_N(k), P_N(k+1)) | N^2 + 3` (`N` odd; vacuous in `S(N)` for even `N`).
- For `d = 2`: `gcd(P_N(k), P_N(k+2)) = 1` for ALL `k in S(N)` (Lean-verified!).
- For `d = 6` (`6 | N`): `gcd(P_{6t}(6j), P_{6t}(6(j+1))) | 9 t^2 - 8`.
1. **Consequence for ANY prime `q ∈ Q_out(N)` with `q ∤ 9 t^2 - 8` (when `6 | N`):**
   `q` can hit NO two consecutive elements `6j, 6(j+1)` of `S(6t)`! In particular, in `H_6` (our `≥ c N / (log N)^2` `P_6` survivors), the primes `q | 9 t^2 - 8` have total count `ω(9 t^2 - 8) ≤ log_5(9 t^2) = O(log N)`, so for `q ≥ z = N^{1/22}`, there are AT MOST **`44`** such primes (`(N^{1/22})^{44} = N^2`)!
2. **Even sharper:** For ANY **odd** `N` with `a(N) = 0`, `gcd(P_N(k), P_N(k+2)) = 1` means `S(N)` contains NO two elements at distance `2` sharing ANY prime factor — so for ANY single prime `q ∈ Q_out(N)`, the hit set `{k ∈ S(N) : q | P_N(k)}` is a **distance-2-free subset of `S(N)`** (and for `q ∤ N^2 + 3`, a **distance-1-free subset** too)!
3. **Honest check:** Does distance-`1, 2, 6` freeness cut the union bound `∑_{q ∈ Q_out^*} (N/q + 2)` below `c N / (log N)^2`? Explain cleanly why the `q`-spaced roots (`k` mod `q`) ALREADY have spacing `≫ 6` for `q ≥ z = N^{1/22}` (unless the TWO distinct roots `r_1, r_2 mod q` happen to satisfy `r_1 - r_2 ≡ ±6 mod q` — which is literally `q | 9 t^2 - 8`!).
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 28 Agent 3:
**Can `Theorem PD-1D-BV` (`25.0%` Global) Be Combined With `Theorem P6-Brun-Richert` (Uniform `P_6`) to Bound `E(X) = {n ≤ X : a(n) = 0}`?**
We now have two orthogonal unconditional Programme A theorems:
1. **`Theorem PD-1D-BV` + W27 A4:** `liminf #{n ≤ X : n ≡ r (mod M), a(n) > 0} / (X / M) ≥ 1/4 = 25.0%` for EVERY fixed `(M, r)` — hence `limsup #{n ≤ X : a(n) = 0} / X ≤ 3/4 = 75.0%` unconditionally (and `≤ 3/4` in every fixed progression `n ≡ r (mod M)`!).
2. **`Theorem P6-Brun-Richert`:** For EVERY `N ≥ N_0`, `≥ c N / (log N)^2` distinct `k ∈ S(N)` (`N^{1/22}`-rough) satisfy `Ω(P_N(k)) ≤ 6` (zero black box!).
**Question:** What unconditional upper bound on `|E(X)|` (even `o(X)`?) is currently known or achievable by combining `P_N(k)` across `n ≤ X`?
Check honestly:
- **Average `P_N(k)` prime count** over `n ≤ X` and `1 ≤ k ≤ n/2`: `∑_{n ≤ X} #{k ≤ n/2 : P_n(k) prime} = ∑_{p ≤ X^2/4} #{(n, k) : k(n-k) = p - 1, 1 ≤ k ≤ n/2, n ≤ X} ≍ X^2 / log X`!
- **Variance / second moment** over `n ≤ X`: `∑_{n ≤ X} (#{k ≤ n/2 : P_n(k) prime})^2` — recall from Wave 10 that the **mean** is `Θ(X / log X)` per `n`, and the **variance** of `π_N` across `N ≤ X` is governed by **4-tuple prime correlations** `(P_N(k_1), P_N(k_2))`!
  **WAIT A SECOND!!** Can **Cauchy–Schwarz / Chebyshev's inequality** on `X_N = #{k ∈ S(N) : P_N(k) prime}` (using the **exact upper-bound 2D sieve** `∑_{n ≤ X} X_n^2 ≤ (C_2_sieve) * X * (X / log X)^2`, versus `E[X_N] = Θ(X / log X)`!) prove **`#{n ≤ X : a(n) > 0} ≥ c_var * X`** — wait: we ALREADY have `25.0%`! What about **Chebyshev / 2nd moment on the *linear* count `#{k ≤ K : P_N(k) prime}`** with `K = X^δ` (`0 < δ < 1/2`)? Does **any** unconditional upper bound on `∑_{n ≤ X} (#primes)^2` give `E(X) = o(X)`?
  NO — because **even with the optimal upper bound `E[X_N^2] ≤ 4 (E[X_N])^2` (sieve factor `4` for pairs of primes!)**, Paley–Zygmund gives `1/4 = 25.0%` (and to prove `E(X) = o(X)` via Chebyshev you need `E[X_N^2] = (1 + o(1)) (E[X_N])^2`, i.e., **the twin-prime / pair-prime asymptotic constant `1` instead of sieve upper bound `4`!** — which requires breaking the parity barrier!).
- State this **exact structural equivalence** cleanly!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest synthesis & roadmap report for Project A109905 Wave 28 Agent 4:
**28-Wave Master Synthesis: Complete Verified Inventory & Exact Open Terminal Barrier.**
Do NOT pretend A109905 is resolved. Produce a crisp, publication-grade 4-section audit:
1. **Verified Unconditional Core** (strictly separating Lean 4 `VERIFIED` — **197** theorems, heading to **201+** in W28! — from prose `PROVED`):
   - **Programme A:** `Theorem PD-1D-BV` (`≥ 25.0%` in every fixed progression `n ≡ r (mod M)`), `moment_no_go_two_atom`, `δ = 0` optimum, **`Theorem P6-Brun-Richert`** (zero black box: `≥ c N/(log N)²` distinct `N^{1/22}`-rough `P_6` in `S(N)`), `richert_ideal_min_eq` (Brun `P_5` no-go `6.8847`), `not_dvd_P_sq_of_ram_simple`.
   - **Programme B:** `no_zero_ge_fortynine` (`49 ≤ N`, `¬N.Prime`), `no_zero_even_ge_fiftyeight`, `no_zero_with_card_S_lt_twelve` (`12 ≤ |S(N)|`), `survFactor_mul_of_dvd_rad`, `card_S_lift_of_rad`, `squarefree_of_card_S_eq_zero`, `smallest_prime_factor_le_half`, `gcd_P_shift_dvd`, `coprime_P_add_two_of_coprime_n`, `primorial_horn_one_bis`, `Theorem J2-Brun` (`r^{11}(log r)^{14}`), `∑_{Q_out ∩ [z, N/2]} 1/q ≫ 1/(log N)²`, `covering_per_prime_ordering`, `omega_N_minimal_unit_int`.
2. **Closed / Refuted / No-Go Routes** (concise 1-line summary of the ~20 closed directions across Waves 1–28).
3. **Exact `CITATION_GAP`s & `HEURISTIC`s** (Chen 1978 `25.53%`, BFI 1986 Thm 10 `28.57%`, Wu 2004 `29.27%`, DHR `P_5` `σ < 6.389`, `PD-Effective (H-EffBV)`, `∑ R(N) ~ C X`, `P_r#` `(loglog N)²` cancellation).
4. **The Exact Terminal Frontier (Class 1 / Difficulty 5):** Outcome A (`conjecture`: explicit `N > 10^9`, `N` even/odd `≥ 49`, `12 ≤ |S(N)|`, `Q_out^*` covering beyond `Y ≲ log N`) vs Outcome B (`noAdditionalZeros`: uniform-in-`N` single-variable prime theorem for `-k² + N k + 1` in `D = N² + 4`).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) to cross **200+ audited theorems** (197 → **201+**!):
1. **`gcd_P_six_mul_step_dvd`**: exact `6 ∣ N` specialization of `gcd_P_shift_dvd` (Wave 28 A1)!
   For all `t j : ℕ` with `j + 1 ≤ t`, if `Nat.Coprime (P (6 * t) (6 * j)) (6 * t)`, then:
   `(Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + 1))) : ℤ) ∣ 9 * (t : ℤ) ^ 2 - 8`.
   (Proof check: `gcd_P_shift_dvd` at `N = 6t, k = 6j, d = 6` gives `gcd ∣ 36 * (36 t^2 + 4 - 36) = 144 * (9 t^2 - 8)`. Since `P (6t) (6j)` is coprime to `6t`, it's coprime to `2` and `3`, hence to `144 = 2^4 * 3^2`, so `gcd ∣ 9 t^2 - 8`!)
2. **`P_six_mul_mid_eq`**: exact symmetry peak identity (Wave 28 A1)!
   For all `t : ℕ` with `1 ≤ t`, `P (6 * (2 * t + 1)) (6 * t) = 9 * (2 * t + 1) ^ 2 - 8`
   (and `P (6 * (2 * t + 1)) (6 * (t + 1)) = 9 * (2 * t + 1) ^ 2 - 8`, by `P_symm`!).
3. **`gcd_P_add_one_dvd`**: exact `d = 1` specialization:
   `∀ {N k : ℕ}, k + 1 ≤ N → Nat.gcd (P N k) (P N (k + 1)) ∣ N ^ 2 + 3`.
4. **`P_even_mul_coprime_two`**: `∀ {N k : ℕ}, Even N → k ≤ N → Nat.Coprime (P N k) N → Odd (P N k)`.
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
        MODEL,
        "--archived",
        "--format",
        "json",
        "--title",
        f"A109905-W28-A{idx}",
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
        "wave": 28,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
