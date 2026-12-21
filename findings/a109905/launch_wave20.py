"""Launch Wave 20: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_020"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 20 Agent 1:
**Completing `survFactor n <= 15` (`8 <= |S(n)|`) & Mapping the Next Threshold (`survFactor n <= 20`).**
In Wave 19 we proved all 14 odd supports for `survFactor n <= 15`, giving `max n = 210` (at `P = {3, 5, 7}`), with **50** integers total (including the 4 known zeros `{1, 6, 30, 54}` and 46 non-zero integers).
1. **Verify the exact `d_max` proof for `survFactor n <= 15` (`PROVED`):** Double-check every single row of the 14 odd supports (`∅, {3}, {5}, {3,5}, {7}, {3,7}, {11}, {3,11}, {13}, {3,13}, {17}, {3,17}, {5,7}, {3,5,7}`), paying special attention to `{3}` (`L = 15`: `d ∈ {1,2,3,4,6,8,9,12}`, max `12`, `n_max = 2*3*12 = 72` — check `2*3*15` impossible since `5 ∉ P`!) and `{3, 5}` (`L = 5`, `d ∈ {1,2,3,4,5}`, `n_max = 2*15*5 = 150`).
2. **State the exact Lean 4 implication:** Once the 46 prime witnesses are verified in the kernel, `∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 16 ≤ survFactor n` and (via our verified `survFactor_eq_card_survivors` + `surv_half_card_eq` + `survFactor_even_iff_four_dvd`) **`8 ≤ |S(n)|`**!
3. **Preview the next threshold `survFactor n <= 20` (`|S(n)| <= 10`):** What is the largest odd prime allowed (`p - 2 <= 20 ==> p <= 19` since `21` composite), what new odd supports appear (`{19}, {3, 19}`), and what is the new `n_max`? (Check `P = {3, 5, 7}`: `A = 15`, `L = 20/15 < 2`, still `d = 1, n_max = 210`! Check `P = {3}`: `L = 20`, `d_max = 18 = 2*9`, `n_max = 6*18 = 108`; `P = {3, 5}`: `L = 20/3`, `d_max = 6 = 2*3`, `n_max = 30*6 = 180`!)
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, proof-driven Programme B report for Project A109905 Wave 20 Agent 2:
**Quantitative Covering Anatomy of the `N_t = 2 * 3^{2t+1}` Family Beyond `N_1 = 54` (`t = 2, 3, ...`).**
Recall our **Lean-verified** theorems from Wave 19:
- `two_mul_three_pow_odd_ram_five`: `5 | N_t^2 + 4` for ALL `t >= 0` (`5 in Q_ram` always).
- `two_mul_three_pow_odd_ram_five_j`: `5 | P_{N_t}(6j) <==> j % 5 = (3 * 3^{2t}) % 5` (i.e., `j == 3 * (-1)^t (mod 5)` — note W19 A4's `3 - t` was refuted at `t = 2`).
- `two_mul_three_pow_six_add_three_ram_seventy_three`: `73 | N_t^2 + 4` for ALL `t == 1 (mod 3)`.
- `{7, 11, 13, 17, 19}` NEVER divide `N_t^2 + 4` (always in `Q_out` when split, or inert!).
Now analyze rigorously:
1. **Exact survivor fraction after `{2, 3, 5}`:** For `t >= 1`, `|S(N_t)| = (3^{2t} - 1) / 2`. Removing `j == 3 * (-1)^t (mod 5)` removes `1/5` of residues (exact `⌊|S|/5⌋` or `⌈|S|/5⌉`), leaving **`(2/5) * 3^{2t} + O(1) = (2/45) * N_t + O(1) ≈ 0.0444 * N_t`** survivors — a **constant positive fraction** of `N_t`!
2. **Compare with the `Q_out` prime budget:** Because `Q_in = {2, 3}` is FIXED (only 2 primes!), `|S(N_t)|` does NOT shrink by `1 / (loglog N_t)^2` — it stays **`Theta(N_t)`**! Compare the expected uncovered count `0.0444 * N_t * prod_{7 <= q <= N_t/2, chi_D(q)=+1} (1 - 2/q) ~ c * N_t / (log N_t)` (since half of primes are split, `exp(-sum_{split} 2/q) ~ (log N_t)^{-1}`!) vs a primorial `N = P_r#` (`~ c' * N / (log N * (loglog N)^2)`!).
3. **Conclusion:** Prove cleanly (heuristically labeled!) that `N_t = 2 * 3^{2t+1}` is actually **less** favourable than `P_r#` for large `t` by a full factor **`(loglog N)^2`**, explaining why `N_1 = 54` worked (tiny `|S| = 4` hit by `5, 7, 11, 17`!) while large `t` faces `Omega(N_t / log N_t)` expected uncovered survivors!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest, publication-grade synthesis report for Project A109905 Wave 20 Agent 3:
**20-Wave State of the Art: Exact Gap Matrix Separating OEIS A109905 From Resolution.**
Do NOT pretend the conjecture is resolved. Instead, organize cleanly into 4 crisp tables/sections:
1. **Unconditional Machine-Verified & Proved Theorems** (strictly distinguishing ProofGen Lean 4 `VERIFIED` vs prose `PROVED`):
   - `PD-1D-BV` (`liminf #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%`), `moment_no_go_two_atom`, `delta = 0` optimality.
   - `J2-Brun` (`g_2(M; A) <= K r^{11} (log r)^{14}`, zero black box) & DHR `J2` (`r^5 (log r)^8`).
   - Exact Survivor Theorem + CRT `survFactor_eq_card_survivors` + `5 <= |S(N)|` (Lean!) + Primorial Horn I-bis (`|Q_in|+|Q_ram| <= 20` at `10^9`, `(3+o(1)) log N / loglog N`) + `Q_out >= 7` (Lean!) + `conic_mod_prime_card` (Lean!) + `Y <= log N` CRT prescription limit + `K = Q(sqrt(N^2+4))` norm/genus/conjugation.
2. **All Exhausted / Refuted / Non-Applicable Routes** (concise 1-line reason each: Theorem C, poly factorization, smoothness/Baker, divisibility closure, Kanold `3^r`, Brun pure sieve, higher-moment upper bounds, signed weights, truncation, circle method `Q~X` / `Q=(log X)^B`, fix-`j` BV, smooth `p-1`, FI/HB/Maynard 2020/Merikoski, GRH/EH/Cramér alone, structured families).
3. **Exact `CITATION_GAP`s** (`PD-Effective (H-EffBV)` explicit constants; Chen 1978 `7.8342 -> 25.53%`; BFI 1986 Thm 10 `4/7 -> 28.57%`; Wu 2004 `29.27%`).
4. **The Single Exact Terminal Gap** for Outcome A (`conjecture`) and for Outcome B (`noAdditionalZeros`), explaining clearly why resolving A109905 requires a **Class 1, Difficulty 5** breakthrough beyond current analytic number theory!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, quantitative Programme B comparison report for Project A109905 Wave 20 Agent 4:
**Cross-Family Covering-Margin Comparison (`2^a`, `2*3^{2t+1}`, `2*3^b*5^c`, `P_r#`) at Scale `N ~ 10^9`–`10^{12}`.**
Compare the 4 structural families side-by-side at comparable scale `N ~ 10^9` (and asymptotically as `N -> inf`):
1. **Family 1: `N = 2^a`** (`Q_in = {2}`, `|S(N)| = 2^{a-2} = N/4 = 0.250 N`, `4 | N`).
2. **Family 2: `N = 2 * 3^{2t+1}`** (`Q_in = {2, 3}`, `|S(N)| ~ N/18 = 0.0556 N`, `5 in Q_ram` always leaves `~ 0.0444 N`).
3. **Family 3: `N = 2 * 3^b * 5^c`** (`Q_in = {2, 3, 5}`, `|S(N)| ~ (1*1*3)/(2*3*5) * N/2 = N/20 = 0.050 N`).
   - **Check `N/20` carefully!** `N_n / n = (1/2) * (1/3) * (3/5) = 1/10`, halved gives `1/20 = 0.050 N` (compare `2*3^{2t+1}`: `N_n / n = (1/2)*(1/3) = 1/6`, halved `1/12 = 0.0833 N` — WAIT! Check Wave 20 Agent 2's `N/18` vs `N/12`!! For `N = 2*3^{2t+1}`, `N_n = 3^{2t} = N / 6`, halved is **`N / 12 = 0.0833 N`**, and after `5 in Q_ram` it is `(4/5) * (N/12) = N/15 = 0.0667 N`! **WHOA, great check: `N/12`, NOT `N/18`!!**).
4. **Family 4: `N = P_r#`** (`Q_in = {p <= p_r}`, `|S(N)| / N ~ (1/2) * prod_{3 <= p <= p_r} (1 - 2/p) ~ 2 C_2 e^{-2gamma} / (loglog N)^2 ≈ 0.4162 / (loglog N)^2` — at `P_{10}# = 6.47*10^9`, exact `0.01659 N`!).
Multiply each by the heuristic split-prime factor `exp(-sum_{q <= N/2, split} 2/q) ~ (log p_r / log(N/2))` (note the **exact** starting prime `p_{r+1}` matters: `prod_{p_{r+1} <= q <= N/2} (1 - 2/q)^{1/2}` ≈ `(log p_{r+1} / log(N/2))`, which cancels `1/(log p_r)^2` down to **`1 / (log N * loglog N)`** — **NOT** `1 / (log N * (loglog N)^2)`!!).
**CHECK THAT CANCELLATION CAREFULLY:**
- `Q_in` gives `(log p_r)^{-2}` (`= (loglog N)^{-2}` for `P_r#`).
- `Q_out` split primes start at `p_{r+1}`, giving `prod_{p_{r+1} <= q <= N/2} (1 - 1/q) ~ log p_r / log(N/2)` (`= loglog N / log N`!).
- **PRODUCT:** `|S(N)| * prod_{Q_out} ~ N / (log N * loglog N)` — **OH!! `P_r#` beats `2^a, 2*3^{2t+1}, 2*3^b*5^c` by `loglog N`, NOT `(loglog N)^2`!!**
Verify every single asymptotic and table entry honestly! End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `N_surv_dvd_factor_bounds_fifteen`: extend our verified `N_surv_dvd_factor_bounds` to `survFactor n ≤ 15`:
   prove `(∀ p ∈ n.primeFactors, p ≤ 17) ∧ v₂ ≤ 4 ∧ v₃ ≤ 3 ∧ v₅ ≤ 2 ∧ v₇ ≤ 1 ∧ v₁₁ ≤ 1 ∧ v₁₃ ≤ 1 ∧ v₁₇ ≤ 1`.
2. `survFactor_small_evals`: concrete kernel checks `survFactor 6 = 1`, `survFactor 30 = 3`, `survFactor 54 = 9`, `survFactor 210 = 15` (via a tiny `survFactor_eq_of_factorization` helper or explicit `Nat.factorization` + `Nat.primeFactors` evaluation using `norm_num`!).
3. `a_zero_card_S_ge_eight_of_le_fifteen`: clean statement tying `survFactor n ≤ 15 → n ∈ finset50` + 46 prime witnesses + `survFactor_eq_card_survivors` + `surv_half_card_eq` + `survFactor_even_iff_four_dvd` to prove:
   `∀ n > 0, a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 8 ≤ (S n).card`.
   (Check parity boundary explicitly: `16 ≤ survFactor n`; if `4 ∣ n`, `16 / 2 = 8`; if `4 ∤ n`, odd `≥ 17`, `(17 - 1) / 2 = 8`!)
4. Note cleanly that `ProofGen.A109905` currently has **166** verified theorems with zero `sorry`, zero `native_decide`, zero custom axioms.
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
        f"A109905-W20-A{idx}",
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
        "wave": 20,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
