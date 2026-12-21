"""Launch Wave 30: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_030"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 30 Agent 1:
**The Divisor-Pair Sumset Reformulation `a(n) > 0 ⟺ n ∈ {k + m : 1 ≤ k ≤ m, km + 1 prime}`.**
1. Prove cleanly the exact equivalence:
   `a(n) > 0 ⟺ ∃ k, m ≥ 1, k ≤ m, k + m = n ∧ (k m + 1).Prime`
   and equivalently, in terms of primes `p` and divisors `d ∣ p - 1`:
   `a(n) > 0 ⟺ ∃ p prime, p ∈ [n, ⌊n^2/4⌋ + 1], ∃ d ∣ p - 1, d + (p - 1)/d = n`.
   (Check edge cases `n = 0, 1, 2, 3, 4, 5, 6`!)
2. Prove the exact quadratic-discriminant reformulation:
   `a(n) = 0 ⟺ ∀ p ∈ [n, ⌊n^2/4⌋ + 1] prime, n^2 - 4p + 4 is NOT a perfect square`
   (and equivalently, for all `s ∈ [0, n - 2]` with `s ≡ n (mod 2)`, `(n^2 + 4 - s^2)/4` is composite).
3. Analyze the **multiplicity** `R(n) = #{k ∈ [1, ⌊n/2⌋] : P_n(k) prime}` vs **divisor-sum** `∑_{n ≤ X} R(n)`:
   express `∑_{n ≤ X} R(n)` EXACTLY as a sum over primes `p ≤ X^2/4 + 1` of a restricted divisor function `τ_X(p - 1) = #{d ∣ p - 1 : d ≤ √(p - 1), d + (p - 1)/d ≤ X}`.
   Give the exact condition on `d` in terms of `(X, p)` (i.e., `d ∈ [d_-(X,p), √(p-1)]`) and show which `p` contribute `τ_X(p-1) ≥ 1` (e.g., `p ≤ X` contributes `d = 1` automatically via `n = p`, while `p ∈ (X, X^2/4 + 1]` requires a *non-trivial* divisor near `√(p-1)`!).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 30 Agent 2:
**Mod-8 / `3 mod 4` Parity Obstructions on `P_6` Survivors When `a(2m) = 0`.**
Recall our Wave 29 A1 exact congruences (for even `N = 2m`, `1 ≤ j ≤ m - 1`):
- `P_{2m}(2j) ≡ 1 (mod 4)` always, so the total multiplicity `n_3 + n_7` of prime factors `q ≡ 3 (mod 4)` dividing `P_{2m}(2j)` is **EVEN** (`0, 2, 4, ...`).
- If `m` is odd (`N ≡ 2 mod 4`), `P_{2m}(2j) ≡ 1 (mod 8)` for ALL `j` (`n_3, n_5, n_7` all same parity).
- If `m` is even (`4 ∣ N`), `P_{2m}(2j) ≡ 1 (mod 8)` for `j` even and `≡ 5 (mod 8)` for `j` odd.
Now combine this with our **zero-black-box Wave 25–26 theorem `P6-Brun-Richert`**:
for `N = 2m ≥ N_0`, `≥ c N / (log N)^2` distinct `k = 2j ∈ S(N)` (`N^{1/22}`-rough) satisfy `Ω(P_N(k)) ≤ 6`!
1. For each such `P_6` survivor `k = 2j ∈ H_6` with `a(2m) = 0`, `Ω(P_{2m}(2j)) ∈ {2, 3, 4, 5, 6}` and `n_3 + n_7 ∈ {0, 2, 4, 6}`.
   Specifically, **if `P_{2m}(2j)` is a semiprime (`Ω = 2`, i.e., `q_1 q_2`)**, then `q_1 ≡ q_2 (mod 4)` ALWAYS; and if `4 ∣ N` with `j` odd (`P ≡ 5 mod 8`), then `q_1, q_2` cannot be congruent mod `8`!
2. Does restricting `Q_out^* = Q_out ∩ [z, N/2]` into its `1 mod 4` and `3 mod 4` subsets (`Q_1, Q_3`) give ANY sharper covering/union-bound obstruction on `H_6` (for instance, forcing `Q_3` to be non-empty or forcing a lower bound on `∑_{q ∈ Q_1} 1/q` or `∑_{q ∈ Q_3} 1/q`)?
   Be brutally honest: check whether `Q_out^* ⊆ {q ≡ 1 (mod 4)}` satisfies `n_3 + n_7 = 0` identically (so NO lower bound on `Q_3` can follow!), and check the exact case `Q_out^* ⊆ {q ≡ 3 (mod 4)}` (here `n_3 + n_7` is even, so `Ω ∈ {2, 4, 6}` only — does that exclude `Ω = 3, 5`? Still allows `q_1 q_2`!).
3. State cleanly the exact **two-sided parity conclusion**: mod-4/mod-8 congruences create local factor-pattern rules but ZERO unconditional lower bound on `|Q_3|` or global obstruction to `a(2m) = 0`.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 30 Agent 3:
**Can Ford (2008) Divisor Distribution or Shifted-Prime Sumset Methods Push `#{n ≤ X : a(n) > 0}/X` Above `25.0%`?**
Use the exact reformulation:
`𝒜(X) := {n ≤ X : a(n) > 0} = {k + m ≤ X : 1 ≤ k ≤ m, k m + 1 is prime}`
`= {n ≤ X : ∃ p prime, p ∈ [n, ⌊n^2/4⌋ + 1], ∃ d ∣ p - 1, d + (p - 1)/d = n}`.
1. Check **Ford (2008)** (*Integers with a divisor in a given interval*, Annals of Math.):
   for `p ≤ X^2/4` with `p ∈ [c_1 X^2, c_2 X^2]` (`0 < c_1 < c_2 < 1/4`), the interval of valid divisors `d ∈ [d_-(X, p), √(p - 1)]` has **constant ratio** `√(p-1) / d_-(X, p) = Θ(1)` (specifically, write `p = α X^2`, `0 < α < 1/4`: then `d_-/X = (1 - √(1 - 4α))/2` and `√p / X = √α`, so `log(√p / d_-) = Θ(1)`!).
   Wait: by Ford (2008) (for **integers** `m`, and Ford's shifted-prime analogue / `p - 1`!), what is the asymptotic fraction of `p ≤ α X^2` having a divisor in `[d_-, √p]`?
   It decays as `(log X)^{-δ} (loglog X)^{-3/2}` where `δ = 1 - (1 + loglog 2)/log 2 ≈ 0.086071`!
   **Check:** Does `(log X)^{-δ}` × `X^2 / log X` (`≈ X^2 / (log X)^{1+δ}`) STILL exceed `X` by a huge margin (`X / (log X)^{1+δ}` representations per `n`? Wait: for `p ≤ c X^2`, the average `τ_X(p-1)` is `Θ(1)` — wait, compare `∑_{p ≤ X^2/4} τ_X(p-1) ≍ X^2 / log X` with `X^2 / (log X)^{1+δ}`: **that means the typical `p` has NO divisor in `[d_-, √p]`, while the rare `p` that do have `~ (log X)^δ` such divisors!**).
2. **OH, WAIT — check the exact implication for `∑_{n ≤ X} R(n)^2`!**
   Does knowing the **distribution of `τ_X(p-1)`** (Ford's upper bound on `#{p : τ_X(p-1) ≥ 1}`) help lower-bound `|𝒜(X)|`?
   Write out the exact Cauchy–Schwarz bound: `|𝒜(X)| ≥ (∑ R(n))^2 / ∑ R(n)^2`!
   Notice `∑ R(n)^2` sums over **pairs of primes `(p_1, p_2)`** sharing the same `n = d_1 + (p_1-1)/d_1 = d_2 + (p_2-1)/d_2`, NOT over a single `p`! So Ford's single-`p` divisor bound does **not** directly reduce the pair-prime sieve constant `4` in `∑ R(n)^2 ≤ (4 + o(1)) X (X/log X)^2`.
   Check honestly whether **any** shifted-prime sumset theorem, large sieve, or multiplication-table theorem beats `25.0%` unconditionally!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 30 Agent 4:
**Asymptotic CRT Balance on `N = P_r# · m` As `r → ∞`: Exact Impossibility Threshold for Covering `S(N)` By Prescribed `Q_out`.**
Fix the primorial `P_r# = ∏_{p ≤ p_r} p` and write `N = P_r# · m` with `m` coprime to `P_r#` (or unrestricted `m ≥ 1`).
1. Compute cleanly the exact survivor count `|S(P_r# · m)|` in terms of `|S(m)|`:
   Recall our **Lean-verified** Wave 23 theorem `card_S_lift_of_rad`:
   if `q` is an odd prime with `q ∤ n`, then `|S(q n)| = q |S(n)| + (q - 1)/2` if `4 ∤ n`, and `q |S(n)| + q/2` if `4 ∣ n`.
   (Wait: since `P_r#` is squarefree and even, for `r ≥ 1`, `4 ∣ P_r#` iff `2 ∣ m`.)
   What is the asymptotic fraction `|S(N)| / N` for `N = P_r# · m` when `m` is fixed vs `m → ∞`?
   Using `∏_{3 ≤ p ≤ p_r} (1 - 2/p) ~ 2 C_2 e^{-2γ} / (log p_r)^2` (and `1/2` from `p = 2`), show:
   `|S(N)| / N ~ (C_2 e^{-2γ}) / (log p_r)^2 * ∏_{p ∣ m, p > p_r} (1 - 2/p)`!
   (Check exact constant: `C_2 = ∏_{p ≥ 3} (1 - 1/(p-1)^2) ≈ 0.66016`, `e^{-2γ} ≈ 0.31523`, `C_2 e^{-2γ} ≈ 0.20810`!)
2. Suppose we attempt to choose `m mod Q` (for `Q = ∏_{p_r < q ≤ Y} q`, using the conic `N^2 - r^2 ≡ -4 (mod q)` from our Lean-verified `conic_mod_prime_card`!) to force `q ∈ Q_out(N)` for ALL primes `q ∈ (p_r, Y]`.
   To keep `N = P_r# · m` valid (i.e., `m ≥ 1`), the CRT modulus must satisfy `Q ≤ N / P_r# = m`, i.e., `Y ≤ (1 + o(1)) log m`.
   Then the remaining uncovered survivor count is:
   `|S(N)| · ∏_{p_r < q ≤ Y} (1 - 2/q)` (or `1 - 1/q` if ramified, worse!).
   Show the exact **asymptotic balance equation**:
   `∏_{p_r < q ≤ Y} (1 - 2/q) ~ (log p_r / log Y)^2`!
   **HOLD ON!! STOP AND LOOK AT THAT CANCELLATION!!**
   `(|S(N)| / N) · ∏_{p_r < q ≤ Y} (1 - 2/q) ~ C_2 e^{-2γ} / (log Y)^2`!!
   **THE `(log p_r)^2` CANCELS COMPLETELY!!**
   So with `Y = (1 + o(1)) log m`, the remaining expected survivor count is:
   `~ (C_2 e^{-2γ}) · (P_r# · m) / (loglog m)^2 → ∞` (for EVERY `r ≥ 1` and `m → ∞`!!)!
   Verify that cancellation explicitly and check whether choosing `p_r = (1 + o(1)) log N` (i.e. `m = 1`, `N = P_r#` itself!) changes the outcome (NO — `m = 1` leaves `Y = 0`, giving `~ 0.2081 N / (loglog N)^2 → ∞`!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 substantive theorems** (Wave 30, crossing **209** audited theorems!):
1. **`P_even_two_j_mod_four`**: for all `m j : ℕ`, `j ≤ m → P (2 * m) (2 * j) % 4 = 1`.
2. **`P_two_mod_four_even_j_mod_eight`**: for all `m j : ℕ`, `Odd m → j ≤ m → P (2 * m) (2 * j) % 8 = 1`.
3. **`P_four_mul_even_j_mod_eight`**: for all `m j : ℕ`, `Even m → j ≤ m → P (2 * m) (2 * j) % 8 = if Even j then 1 else 5`.
4. **`a_pos_iff_exists_sum_mul_prime`**: exact divisor-pair sumset characterization of A109905:
   `∀ {n : ℕ}, a n > 0 ↔ ∃ k m : ℕ, 1 ≤ k ∧ k ≤ m ∧ k + m = n ∧ (k * m + 1).Prime`.
   (Use our existing `a_pos_iff` from `BasicLemmas.lean`: `a n > 0 ↔ ∃ k ∈ Finset.Icc 1 (n / 2), (P n k).Prime`! In the forward direction take `m := n - k`; in the backward direction take `k` and note `k ≤ n / 2` and `n - k = m`!)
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
        f"A109905-W30-A{idx}",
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
        "wave": 30,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
