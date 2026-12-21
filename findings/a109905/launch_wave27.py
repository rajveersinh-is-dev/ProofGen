"""Launch Wave 27: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_027"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, original algebraic number theory report for Project A109905 Wave 27 Agent 1:
**Exact Resultant Identity for `gcd(P_N(k), P_N(k + d))` and Its Covering Consequences.**
We verified symbolically:
`4 * d^2 * P_N(k) + (P_N(k + d) - P_N(k) + d^2)^2 = d^2 * (N^2 + 4)` for all `N, k, d in Z`!
Consequently, every common divisor `g` of `P_N(k)` and `P_N(k + d)` satisfies:
`g | d^2 * (N^2 + 4 - d^2)`!
1. **Verify and generalize this exact identity** (notice `P_N(k+d) - P_N(k) = d*(N - 2k - d)`, so `g | d^2*(N^2 + 4 - d^2)` follows in 2 lines!).
   Specialize to:
   - `d = 1`: `gcd(P_N(k), P_N(k + 1)) | N^2 + 3` (independent of `k`!).
   - `d = 2`: `gcd(P_N(k), P_N(k + 2)) | 4 * N^2` (**WAIT A SECOND!!** `d^2*(N^2 + 4 - d^2) = 4 * N^2`!! So for ANY `N` and ANY `k` in `S(N)`, `gcd(P_N(k), N) = 1` and `2 ∤ P_N(k)` (for even `N`) **implies `gcd(P_N(k), P_N(k + 2)) = 1` FOR ALL `k in S(N)`!!** Check `N = 6`: `S = empty`. Check `N = 30`: `S = {12}`. Check `N = 54`: `S = {6, 12, 18, 24}` (`d = 6`). Check `N = 10`: `k=2 (17), k=4 (25)` -> `gcd(17, 25) = 1`! Check `N = 20`: `k=2 (37), k=4 (65), k=6 (85), k=8 (97)`: `gcd(37,65)=1, gcd(65,85)=5` (5|20 so not in `S`!), `gcd(85,97)=1`!).
   - **WHOA!! WHAT A GORGEOUS, BRAND-NEW, CLASS 2–3 THEOREM:**
     *For every even `N` and every `k` with `k, k + 2 in S(N)`, `P_N(k)` and `P_N(k + 2)` are ALWAYS COPRIME!*
   - Check `d = 2 * m` generally: `gcd(P_N(k), P_N(k + 2m)) | 4 m^2 (N^2 + 4 - 4 m^2)`, and for `k, k + 2m in S(N)` (even `N`), strip `2`: **`gcd(P_N(k), P_N(k + 2m)) | m^2 * (N^2 / 4 + 1 - m^2)`**!
   - Also check `d = 6` (for `6 | N`, consecutive elements of `S(N)` are `6j, 6(j+1)`!):
     `gcd(P_N(6j), P_N(6(j+1))) | 36 * (N^2 - 32)`! Since `gcd(P_N(6j), N) = 1` and `6 | N`, **strip `36`**: **`gcd(P_N(6j), P_N(6(j+1))) | (N/6)^2 * 36 - 32` -> divide by 4: `9 (N/6)^2 - 8` (odd!)**.
2. **Consequence for covering:** For `6 | N` and `q | P_N(k), P_N(k + d)`, `q` divides `d^2(N^2 + 4 - d^2)`. Can this rule out small `q` from hitting pairs `(k, k + d)` with `d = 1, 2, 3`? State the exact corollary cleanly!
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, honest probabilistic/heuristic Programme B report for Project A109905 Wave 27 Agent 2:
**Exact Bateman–Horn / Extreme-Value `L(1, χ_{N²+4})` Heuristic for `Pr(a(N) = 0)` on `P_r#` and General `N`.**
Remember clearly: heuristics are NOT proofs (label every heuristic claim `HEURISTIC`, never `PROVED`!).
1. **Compute the exact `loglog N` cancellation for `N = P_r#` (`4 ∤ P_r#`):**
   - Survivor count: `|S(P_r#)| = (survFactor(P_r#) - 1) / 2 ~ (1/2) * 2 C_2 e^{-2γ} N / (loglog N)^2 = C_2 e^{-2γ} N / (loglog N)^2 ≈ 0.4162 N / (loglog N)^2`.
   - Conditional primality of `P_N(k)` given `k in S(P_r#)` (no prime factors `≤ p_r`):
     the local factor at `p ≤ p_r` is boosted by `1 / ∏_{p ≤ p_r} (1 - ν_p / p) ~ (loglog N)^2 / (2 C_2 e^{-2γ})`, while the remaining primes `p > p_r` contribute `1 / L(1, χ_{N²+4})` (with `L(1, χ_D) ≪ log D` unconditionally, `≪ loglog D` on GRH).
   - Product (expected number of primes in `S(P_r#)`):
     `E[#primes in S(P_r#)] ~ c * N / (log N * L(1, χ_{N²+4}))`.
   - Check the **`(loglog N)^2` cancellation** carefully: does `|S| * (1/V(p_r))` cancel `(loglog N)^2` identically, leaving `N / (log N * L(1, χ_D))`?
2. **Test the summability of `Pr(a(N) = 0) ≈ exp(-c N / (log N * L(1, χ_D)))`:**
   - For typical `N` (`L(1, χ_D) = Θ(1)`): `exp(-c N / log N)`.
   - Even for the worst-case unconditional `L(1, χ_D) ≪ log N`: `exp(-c N / (log N)^2)`.
   - Compare with the known zeros `{1, 6, 30, 54}` and `P_r#` (`N = 6, 30`!). Why does the heuristic strongly favor Outcome B (`noAdditionalZeros`, zero new zeros for `N > 10^9`) while leaving zero unconditional path to proving it?
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp analytic sieve report for Project A109905 Wave 27 Agent 3:
**Auditing `P_5` Uniformly in `N` via DHR / Ankeny–Onishi (`κ = 2`) Beyond Wave 26's Brun Floor `6.8847`.**
In Wave 26 Agent 2, we proved (Lean-verified `richert_ideal_min_eq`):
`ϖ_id,min(σ) = 2 log(σ + 1) + 2` at `α* = (σ + 1)/(2σ + 1), s* = 2σ + 1`.
- For zero-black-box Brun (`σ ≥ 10.5`), the floor is `6.8847 > 6` (`P_5` impossible for plain Richert + Brun).
- For DHR (`β_2 ≈ 4.2665`), the floor drops to `5.3229 < 6`, leaving error allowance `≤ 0.677` at `σ = 4.2665` (`0.590` at `4.5`, `0.256` at `5.5`, `0.108` at `6.0`), and requiring `σ < e^2 - 1 ≈ 6.3890`!
1. **State the exact DHR (`κ = 2`) differential-delay equations** for `f_2(s), F_2(s)` (Diamond–Halberstam–Richert 1988/2008):
   `(s^2 F_2(s))' = 2 s f_2(s - 2)` and `(s^2 f_2(s))' = 2 s F_2(s - 2)` for `s > α_2, β_2` respectively, with `s^2 F_2(s) = A_2` on `0 < s ≤ α_2` and `f_2(s) = 0` on `0 < s ≤ β_2` (verify the exact `α_2, β_2` system!).
2. **Recall Ankeny–Onishi (1964) / Selberg `κ = 2` upper bound `F_2^{AO}(s) = 1 / σ_2(s)`:**
   where `u σ_2'(u) = 2 σ_2(u) - 2 σ_2(u - 2)` (`σ_2(u) = (u/2)^2 / Γ(3)` for `0 < u ≤ 2`, multiplied by `e^{2γ}`!).
   Check honestly: at `σ = 5.5` (`F_2(5.5) ≈ ?`, `f_2(12) ≈ ?`) vs `σ = 6.0`, **does DHR give `P_5` uniformly in `N`** (remember we also know `P_6` is already **100% zero-black-box**)?
3. **Give an honest verdict (`PROVED` / `CITATION_GAP` / `OPEN`)**: clearly distinguish exact DDE equations from unverified numerical table values of `f_2, F_2` (never fabricate a decimal!).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A report for Project A109905 Wave 27 Agent 4:
**Congruence-Class Refinement of `Theorem PD-1D-BV` (`25.0%` in Every Fixed Residue Class `n ≡ r (mod M)`!).**
Recall our `Theorem PD-1D-BV` (Waves 6–9, Lean-verified backbone `paley_zygmund_card_biUnion_ge`, `linear_form_elim`, `gcd_linear_form_elim`):
Using `k = P_r# · m ≤ (log X)^2`, we proved `liminf_{X → ∞} #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%` unconditionally for ALL `n ≤ X`.
1. **Check every residue class `n ≡ r (mod M)`** for ANY fixed `M ≥ 1` and `r mod M` (especially `M = 2`: even vs odd; `M = 4`: `0, 2 mod 4`; `M = 6`: **`6m`**, the exact class containing `{6, 30, 54}`!!):
   Does fixing `n ≡ r (mod M)` preserve `liminf #{n ≤ X, n ≡ r (mod M) : a(n) > 0} / (X / M) ≥ 1/4 = 25.0%`?
   **Check `p | M` carefully!**
   - For `M = 6, r = 0` (`n = 6m`): `k = P_r# · m` (with `r ≥ 3`, so `6 | k`) has `P_{6m}(6j) = 36 j(m - j) + 1`, which is **automatically coprime to `2` and `3`** (`p ∈ {2, 3}` factors of `E[S_p]` become `1`, same as the `r → ∞` limit!).
   - What about **`M = 2, r = 1` (odd `n`)**? Since `k = P_r# · m` is even, `P_n(k)` is ALWAYS odd (`2 ∤ P_n(k)`!) — same `2`-adic factor `1`!
   - What about **`M = 4, r = 0` vs `r = 2`** (`n = 4t` vs `n = 4t + 2`)? Check the `2`-adic factor of `E[S_2]` and `E[g_2]` when `k` is even!
   - What about a general fixed `M` and `r mod M` with `p | M`? Choose `k` divisible by `P_r#` with `r` large enough that `M | rad(k)` (so `p | M ==> p | k ==> P_n(k) ≡ 1 (mod p)` identically — **no local factor loss at `p | M`!**).
   - **Check Bombieri–Vinogradov!** Does adding the fixed congruence `n ≡ r (mod M)` (with `M` fixed, `M = O(1)`) change the level `1/2 - ε` of BV? NO (`M * q` is still `≤ X^{1/2} / (log X)^B`!).
2. **State the exact theorem cleanly:** *For every fixed `M ≥ 1` and `r ∈ ℤ`, `liminf_{X → ∞} #{n ≤ X : n ≡ r (mod M), a(n) > 0} / (X / M) ≥ 1/4`!*
   (Check whether ANY residue class `r mod M` gets strictly **above** `25.0%` — remember `r → ∞` already absorbs all small primes into `k`, so the limit is `1/4` uniformly for every `(M, r)`!)
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for:
1. **`gcd_P_shift_dvd`**: exact resultant divisibility theorem (Wave 27 A1)!
   `∀ {N k d : ℕ}, k + d ≤ N → Nat.gcd (P N k) (P N (k + d)) ∣ d ^ 2 * (N ^ 2 + 4 - d ^ 2)`
   (Note: handle `d^2 ≤ N^2 + 4` explicitly, OR state in `ℤ`: `∀ {N k d : ℕ}, k + d ≤ N → (Nat.gcd (P N k) (P N (k + d)) : ℤ) ∣ (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - (d : ℤ) ^ 2)` — cleaner, zero truncated-subtraction edge case at `d > N`!!).
   Also state the gorgeous corollary **`coprime_P_add_two_of_even_survivor`**:
   `∀ {N k : ℕ}, Even N → k + 2 ≤ N → Nat.Coprime (P N k) N → Nat.Coprime (P N k) (P N (k + 2))`!
   (Wait: check `2 ∤ P N k` from `Nat.Coprime (P N k) N` and `Even N`! Then `gcd(P N k, P N (k+2))` divides `4 * N^2` and is coprime to `2` AND to `N`, hence `= 1`!!)
2. **`odd_P_of_odd_n`**: `∀ {N k : ℕ}, Odd N → k ≤ N → Odd (P N k)`.
3. **`squarefree_of_card_S_eq_zero`**: using our Lean-verified `card_S_lift_of_rad`:
   `∀ {n : ℕ}, 2 ≤ n → ((Finset.Icc 1 (n / 2)).filter fun k => ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card = 0 → Squarefree n`!
   (Proof check: from `card_S_lift_of_rad`, `q = n / rad n` satisfies `q / 2 = 0` if `4 ∣ n` — impossible since `4 ∣ n ⇒ q` even `≥ 2`! — and `(q - 1) / 2 = 0` if `¬ 4 ∣ n`, with `q` odd so `q = 1`, hence `n = rad n`, which is squarefree!)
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
        f"A109905-W27-A{idx}",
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
        "wave": 27,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
