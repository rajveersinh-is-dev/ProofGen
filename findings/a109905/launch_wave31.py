"""Launch Wave 31: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_031"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 31 Agent 1:
**Small-Prime `Q_out` Classification (`q ∈ {7, 11, 13, 17, 19}`) & Parity-Lattice Resonance for `N = 6t`.**
Recall: `P_N(k) = k(N - k) + 1`, `Q_ram ⊆ {q prime : q ≡ 1 (mod 4)}`, `Q_out ⊆ {q prime : q ≥ 7}`.
1. For each prime `q ∈ {7, 11, 13, 17, 19}`, compute the exact partition of `N mod q` into:
   - `Q_in`: `N ≡ 0 (mod q)`
   - `Q_ram`: `N^2 + 4 ≡ 0 (mod q)` (only `q ∈ {13, 17}` here!)
   - `Q_out`: `((N^2 + 4)/q) = +1` (and list the exact two roots `k_1, k_2 mod q` for `P_N(k) ≡ 0 (mod q)` in each `Q_out` class!)
   - `inert`: `((N^2 + 4)/q) = -1`.
   Verify every single residue class sums to `q`!
2. Notice the **trivial zero-root phenomenon** for `q ∈ Q_out`:
   **Wait!! When does `q ∣ P_N(k)` have root `k ≡ 0 (mod q)`?!**
   `P_N(0) = 1 ≢ 0 (mod q)` — NEVER! (My earlier quick check had a slip; verify explicitly: `k_1 k_2 ≡ -1 (mod q)`, so neither root is EVER `0 mod q`!)
   What IS the exact **arithmetic constraint** on the two roots `{k_1, k_2} mod q`?
   Prove: `k_1 + k_2 ≡ N (mod q)` AND `k_1 k_2 ≡ -1 (mod q)`!
   Consequently, if `q = 7` is in `Q_out` (`N ≡ ±2 mod 7`), what is the EXACT unordered pair `{k_1, k_2} mod 7`?
   Check: `k(2-k)+1 ≡ 0 (7) ⇒ k^2 - 2k - 1 ≡ 0 (7) ⇒ (k-1)^2 ≡ 2 (7) ⇒ k-1 ≡ ±3 (7) ⇒ k ∈ {4, 5}`!
   So at `N = 30 ≡ 2 (7)`, `k ≡ 4, 5 (7)`: `k = 12 ≡ 5 (7)` gives `P_30(12) = 217 = 7 · 31`!
3. For `N = 6t` with `k = 6j`, rewrite the root condition as `6j ≡ k_1, k_2 (mod q)` (since `gcd(6, q) = 1` for `q ≥ 7`). Check whether any choice of `(N mod q)` allows `q = 7` (or `{7, 11}`) to cover **more** than `2/q` of the `6`-sublattice residues (exact asymptotic & exact finite-period counts for `N = 30m`!).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 31 Agent 2:
**General Theory of `survFactor n ≤ B` Lower Bounds (Beyond `B = 23` / `12 ≤ |S(N)|`).**
Recall our Lean-verified theorems (209 total):
- `survFactor n = ∏_{p ∣ n, p odd} (p - 2) * ∏_{p ∣ n} p^{v_p(n) - 1}` (wait: double-check exact definition for even `n`: `v_2(n) ≥ 1 ⇒ 2^{v_2(n) - 1}` factor!).
- `no_zero_with_card_S_lt_twelve`: `a n = 0 ∧ n ∉ {1, 6, 30, 54} ⇒ 24 ≤ survFactor n ∧ 12 ≤ |S(n)|` (72-element set, `max n = 210`).
- `no_zero_ge_fortynine`: `49 ≤ n ∧ ¬ n.Prime` (and `58 ≤ n` if even).
1. **Pure-theory bound on `max {n : survFactor n ≤ B}`:**
   Prove cleanly that for any odd prime `p ∣ n` with `p ≥ 5`, `p - 2 ≤ B`, and for any `n` with `survFactor n ≤ B`:
   - `2^{v_2(n) - 1} ≤ B` (if `2 ∣ n`)
   - `3^{v_3(n) - 1} ≤ B` (if `3 ∣ n`)
   - for `p ≥ 5`, `(p - 2) p^{v_p(n) - 1} ≤ B`.
   Wait: **what is `max {n : survFactor n ≤ B}` asymptotically as `B → ∞`?!**
   Compare the candidates:
   - `n = 2 * 3 * B` (if `B` prime? No, `p = B + 2`: `survFactor(2 * 3 * (B+2)) = 1 * 1 * B = B`! Giving `n = 6(B + 2)`!)
   - `n = 2 * 3 * 5 * 7 = 210` (`survFactor = 1 * 1 * 3 * 5 = 15`, so `n / survFactor = 14`!)
   - `n = 2 * P_r#`: what is `max_{n} n / survFactor(n)`? It is `∏_{p ∣ n, p odd} p/(p-2)` × `2` (if even), which grows like `(loglog n)^2`!!
   **SO `max {n : survFactor n ≤ B} ≍ B (loglog B)^2`!!**
2. Compute explicitly (by pure support factoring, NO brute force!) which **new** odd primes & prime-power supports enter between `B = 23` and `B = 31` (`16 ≤ |S(N)|`):
   namely `survFactor ∈ {24..31}`! Check `n = 2 * 3 * 5 * 11 = 330` (`survFactor = 1*1*3*9 = 27`!), `n = 2 * 3 * 5 * 7 * ...` (`3*5*9 = 135 > 31`), `n = 4 * 3 * 5 * 7 = 420` (`2*1*3*5 = 30`!).
   Identify whether `n = 420` (`survFactor = 30`) is the maximum for `B = 31`, and check the exact growth of the support table (`B = 23 → 12`, `B = 31 → 16`, `B = 39 → 20`).
3. Honestly note why pushing `B` from `23` to `31` (or even `1000`) is **purely incremental** against Outcome A (`N > 10^9`) and CANNOT resolve A109905 alone.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 31 Agent 3:
**Blueprint for a Zero-Black-Box, Interval-Certified DHR `κ = 2` Proof of `P_5` Inside `S(N)`.**
Recall:
- In Waves 25–26 we proved **`Theorem P6-Brun-Richert`** uniformly for all `N ≥ N_0` with **zero black box** (pure Brun combinatorial sieve, explicit `lgamma` certificate!).
- In Wave 29 A3 we saw plain Richert + **DHR `κ = 2`** (`α_2 ≈ 5.357727, β_2 ≈ 4.266450`, Table 17.1) gives **`P_5`** conditionally on the DHR table (`CITATION_GAP`).
**Question:** What is the **EXACT** self-contained mathematical proof structure of Diamond–Halberstam–Richert's `κ = 2` sieve (JNT 1988, Vol. 28, pp. 306–346; *A Higher-Dimensional Sieve Method*, 2008) needed to certify `f_2(s)` and `F_2(s)` **without trusting any printed table**?
1. State the exact **DDE system** for `σ_2(u)` (Ankeny–Onishi function, initial condition on `(0, 2]`), and the exact **continuous solutions `F_2(u), f_2(u)`** defined on `(0, ∞)` by:
   - `(u^2 F_2(u))' = 2 u f_2(u - 1)` for `u > α_2`
   - `(u^2 f_2(u))' = 2 u F_2(u - 1)` for `u > β_2`
   - `F_2(u) = 1/σ_2(u)` for `0 < u ≤ α_2`, `f_2(u) = 0` for `0 < u ≤ β_2`
   (WAIT: verify whether the boundary condition at `α_2, β_2` is `1/σ_2(u)` OR `A_2 / u^2`! In DHR 1988, `F_2(u) = 1/σ_2(u)` for `0 < u ≤ α_2` — Wait: check `σ_2(2) = 2^{-2} e^{-2γ} / 2! * 4 = e^{-2γ}/2 ≈ 0.1576`, whereas in DHR `F_κ(u) = 1/σ_κ(u)` for `0 < u ≤ α_κ` IS the Ankeny–Onishi Selberg upper bound? Check `u → ∞` and state the EXACT DHR eq. (2.1)–(2.7)!).
2. Explain the **exact adjoint polynomials `p_2(u), q_2(u)`** (or Laplace-integral representations) used by DHR to uniquely determine `(α_2, β_2)` and prove **rigorously** that ANY pair `(α, β)` satisfying the two adjoint sign inequalities brackets `(α_2, β_2)`!
3. Give the **exact Richert weighted-sieve inequality** with `κ = 2`, `μ = 2` (`P_N(k) ≤ N^2/4 = D^{2+o(1)}`), **keeping the `2/t` measure factor** (fixing W29 A3's omission!):
   `W_2(u, α) := ∫_α^1 (F_2(u(1 - t)) / f_2(u)) · (1 - α/t) · (2 / t) dt`
   (Wait: check the upper limit `1` vs `1 - 1/u` and `α = 1/u` vs free `α ∈ [1/u, 1]`, AND check `λ = μ / α = 2 / α`! For `P_5`, we need `2/α + W_2(u, α) < 6`, or with standard `Ω ≤ 1/δ_y + 1/λ` — check the exact exponent relation carefully so there is NO factor-of-2 bug!).
4. State clearly which single step in converting DHR's continuous `f_2, F_2` theorem into a **finite-`N` theorem** requires the most formalization work (the Buchstab induction / Rosser–Iwaniec cutoff error term!).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous literature-and-barrier report for Project A109905 Wave 31 Agent 4:
**The Hardy–Littlewood `n = p + k^2` Reformulation of Even A109905 (`a(2m) = 0 ⟺ m^2 + 1 ≠ p + r^2`).**
Recall our clean exact identity for even `N = 2m` (`m ≥ 1`):
`a(2m) = 0 ⟺ ∀ r : ℕ, ∀ p prime, p + r^2 ≠ m^2 + 1`.
(Since `P_{2m}(k) = (m^2 + 1) - (m - k)^2`, setting `r = |m - k| ∈ [0, m - 1]` gives `p + r^2 = m^2 + 1`; and if `r ≥ m`, then `p + r^2 ≥ 2 + m^2 > m^2 + 1`!)
1. Connect this directly to the **classical Hardy–Littlewood (1923) problem `n = p + k^2`**, specifically the exceptional set:
   `E_{HL}(X) := #{n ≤ X : n ≠ p + k^2 for all primes p and integers k ≥ 0}`.
   State accurately the known unconditional history (**be conservative and exact — do NOT invent unverified decimal exponents!**):
   - Davenport–Heilbronn (1937): `E_{HL}(X) = o(X)`
   - Miech (1968): `E_{HL}(X) ≪ X (log X)^{-A}` for any `A > 0`
   - Brünner–Perelli–Pintz (1989): `E_{HL}(X) ≪ X^{1 - δ}` for some small effective `δ > 0` (also under GRH: `≪ X^{1/2 + ε}`!)
   - Modern circle-method improvements (e.g., Li, Wang, Baker–Li — state only the structural threshold without guessing unverified digits!).
2. **The thin-sequence barrier:** `{m^2 + 1 : m ≤ Y}` has size `Y = √X` inside `[1, X]`.
   - Even **GRH** gives only `E_{HL}(X) ≪ X^{1/2 + ε}`, which is **larger than `Y = X^{1/2}` by `X^ε`**!!
   - Therefore **neither unconditional `E_{HL}(X) ≪ X^{1 - δ}` nor even GRH for `E_{HL}(X)`** suffices to rule out `m^2 + 1 ∈ E_{HL}(X)` for all large `m`!
3. **Wait — what about the *direct* `m`-averaged count** `#{m ≤ Y : m^2 + 1 ≠ p + r^2}`?
   That is literally our even-`n` restriction of `PD-1D-BV` (`≥ 25.0%` of `m ≤ Y` satisfy `a(2m) > 0`, i.e., `≤ 75.0%` exceptions — **NO** `o(Y)` bound is known!).
   Explain why the circle method for `∑_{m ≤ Y} |R_{p+r^2}(m^2 + 1)|^2` (even averaged over `m ≤ Y`!) runs into the exact same minor-arc / `X^ε` barrier we identified in Waves 17–18.
4. Contrast this honestly with the **Hardy–Littlewood singular series** `𝔖(m^2 + 1) ≫ 1/log m` (unconditional) and `≫ 1/loglog m` (GRH): heuristically `Pr(a(2m) = 0) ≲ exp(-c m / log m)` (strongly favoring Outcome B), yet no known unconditional theorem rules out infinitely many zeros.
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 crystal-clear theorems** (Wave 31, crossing **213** audited theorems!):
1. **`a_even_eq_zero_iff_ne_prime_add_sq`**: for all `m : ℕ` with `1 ≤ m`,
   `a (2 * m) = 0 ↔ ∀ p r : ℕ, p.Prime → p + r ^ 2 ≠ m ^ 2 + 1`.
   (Use `a_eq_zero_iff` or `a_pos_iff` + `P_even_eq_sq_sub_sq`: if `p + r^2 = m^2 + 1`, then `r ≤ m - 1` since `p ≥ 2`, so take `k := m - r ∈ [1, m]` and `P (2*m) k = p`!)
2. **`a_zero_iff_forall_parity_composite`**: for all `n : ℕ` with `2 ≤ n`,
   `a n = 0 ↔ ∀ s : ℕ, s + 2 ≤ n → s % 2 = n % 2 → ¬ ((n ^ 2 + 4 - s ^ 2) / 4).Prime`.
   (Use `k := (n - s) / 2 ∈ [1, n / 2]`, verify `4 * P n k = n^2 + 4 - s^2`!)
3. **`seven_not_dvd_sq_add_four`**: for all `N : ℕ`, `¬ (7 ∣ N ^ 2 + 4)` (so `7 ∉ Q_ram(N)` for ALL `N`!).
4. **`seven_dvd_P_iff_of_mod_two_five`**: for all `N k : ℕ` with `k ≤ N` and `N % 7 = 2 ∨ N % 7 = 5`,
   `7 ∣ P N k ↔ (k % 7 = 4 ∨ k % 7 = 5) ∧ N % 7 = 2 ∨ (k % 7 = 2 ∨ k % 7 = 3) ∧ N % 7 = 5`.
   (Check: for `N ≡ 2 (7)`, `k(2-k)+1 ≡ 0 (7) ⇒ k ∈ {4, 5}`; for `N ≡ 5 (7)`, `k(5-k)+1 ≡ 0 (7) ⇒ k ∈ {2, 3}`!)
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
        f"A109905-W31-A{idx}",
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
        "wave": 31,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
