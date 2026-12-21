"""Launch Wave 25: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_025"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **line-by-line adversarial proof audit** for Project A109905 Wave 25 Agent 1:
**Complete Zero-Black-Box Audit of Uniform-in-`N` `P_7(P_N(k))` Inside `S(N)` (`b=2, δ=0.25, c=1.01, s=22.1, α=0.50`).**
Exact corrected parameters (replacing W24 A2's `I(s)` and `S=(j+1)δ` typos):
- `A_N = {P_N(k) : 1 <= k <= floor(N/2)}`, `X = floor(N/2)`, `M = N^2/4 + 1`, `D = N^{0.99}`.
- `ρ_N(p) <= 2` for all odd `p`, `ρ_N(2) <= 1`.
- Peel off primes `< C_1 = 1000` (`P_0 = prod_{p < C_1} p = O(1)`): split `[1, X]` into residue classes mod `P_0` (keeping only `k` with `(P_N(k), P_0) = 1`, which preserves `V(C_1)` identically!). For every `p >= C_1`, `2/p <= 0.002`, so `(1 - 2/p)^{-1} <= exp(1.01 * (2/p))` (`c = 1.01`).
- Brun combinatorial sieve (`κ = 2`) on `[C_1, z)` with `z = D^{1/s}`, `s = 22.1`, blocks `[z_{j+1}, z_j)` where `z_j = z^{e^{-jδ}}`, `δ = 0.25`, `b = 2`:
  - Upper sieve `χ^+`: `s_0^+ = 2b + 2/(e^δ - 1) = 4 + 7.0416 = 11.0416`.
  - Lower sieve `χ^-`: `s_0^- = 2b - 1 + 2/(e^δ - 1) = 10.0416` (or `b_f = 6`, `s_0 <= 19.04 < 22.1`, `E_f < 10^{-9}`).
  - `S_j <= 2*(j+1)*δ = 0.5*(j+1)`, `T_j = 2b + 2j = 4 + 2j`, `E_u = sum_{j>=0} exp(1.01*S_j) * S_j^{T_j}/T_j! = 0.019013`.
- Richert weights `y = D^{0.50}`, `s' = log(D/p)/log z >= 11.05 > 11.0416` for all `z <= p < y`:
  - `I_bare(22.083, 0.5) = 2*(log(11.0416) - 1 + 2/22.083) = 2.9845`.
  - `R = (1 + E_u)/(1 - E_f) <= 1.0191`.
  - `Ω < R * I_bare + 4/0.99 = 3.0415 + 4.0404 = 7.0819 < 8` (`P_7`!).
- **AUDIT EVERY SINGLE STEP ADVERSARIALLY:**
  1. Check the `p < C_1` peeling step: does splitting `k` mod `P_0` multiply the remainder `∑_{d <= D} |r_d|` by `P_0`? (Is `P_0 = O(1)` absorbed into `o(X / (log N)^2)`? Check `D = N^{0.99}` vs `X = N/2`!)
  2. Check `S_j <= 2(j+1)δ` when `p` ranges over `[z_{j+1}, z_j)`: by Mertens, `∑_{z_{j+1} <= p < z_j} 2/p = 2δ + O(1/log z_{j+1})`. **WHOA! Check the small blocks near `C_1`!** Since `z_{j+1} >= C_1` is FIXED (`C_1 = 1000`), `O(1 / log C_1)` is NOT `→ 0` unless `C_1 = C_1(N)` grows slowly (e.g., `C_1 = loglog N`?! No, `P_0` would grow too fast! Just pick **`C_1` a sufficiently large absolute constant** so `∑_{z_{j+1} <= p < z_j} 2/p <= 2δ + 0.005` — **WAIT**: verify by Mertens `O(1/log C_1)` handles ALL blocks down to `C_1`, and `S_j = ∑_{i=0}^j (2δ + 0.005)` still gives `E_u < 0.05`!).
  3. Check `p^2 ∣ P_N(k)` (`e >= 2`) contribution for `z <= p < y`: `∑_{p >= z} (2 X / p^2 + 2) << X / z + y = o(X / (log N)^2)`!
  4. Check `k ∈ S(N)` deletion (`card_non_survivor_dvd_ge_z_le`).
  5. Give an honest verdict: is **zero-black-box uniform-in-`N` `P_7` inside `S(N)`** completely watertight, or is there ANY remaining hidden lemma?
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a razor-sharp analytic sieve report for Project A109905 Wave 25 Agent 2:
**Can Zero-Black-Box Brun-Richert Push `7.0816 → < 7.0` (`P_6` Uniformly in `N`, Zero Tables!)?**
We are literally **`0.0816`** away from a 100% zero-black-box, uniform-in-`N` **`P_6`** theorem inside `S(N)`!
(`b = 2, δ = 0.25, c = 1.01, α = 0.50, s = 22.083`: `R * I_bare + 4/0.99 = 1.0190 * 2.9845 + 4.0404 = 7.0819`!)
Investigate THREE completely rigorous elementary improvements:
1. **Replace `D = N^{0.99}` by `D = N / (log N)^4` (`ε → 0`!):**
   `4 / 0.99 = 4.0404` drops to **`4.0000 + o(1)`** — **that ALONE saves `0.0404`** (`7.0819 → 7.0415`)!! Check whether `∑_{d ≤ D} 2^{ω(d)} ≪ D log D = N / (log N)^3 = o(X / (log N)^2)`! **CHECK `log^3` vs `log^2`:** `D log D / (N / (log N)^2) = 1 / log N → 0`!! **EXACT!!**
2. **Tighten `S_j = ∑_{i ≤ j} 2/p` & `T_j = 2b + 2j` (exact `z_j`-weighted `s_0^+`!)**:
   For the upper sieve `χ^+` at `b = 2, δ = 0.25`, **`2b` primes are in block `0` (`[z_1, z_0)`), NOT all at `z_0`? No, worst case is all `2b` at `z_0`**, **HOWEVER** what about **changing `b` or `δ` or optimizing `α` (remember `α = 0.52` saved `0.017`!)**?
   Also check: **`D / p` has `p` variable, so we do NOT have to evaluate `F_2` at the worst-case `s' = s(1 - α) = 11.04` everywhere in the integral!** For `t ∈ [1/s, 1/2]`, `s'(t) = s(1 - t)` runs from `s(1 - 1/s) ≈ 21` down to `11.04`! For `t ≤ 0.35`, `s'(t) ≥ 14.3` where `E_u(s') < 0.001` (almost `1.000`, NOT `1.0190`!)! Compute how much `∫_{1/s}^{0.5} (1 - 2t)(2/t) E_u(s(1-t)) dt` saves vs the flat `E_u(11.04) * I_bare = 0.0190 * 2.9845 = 0.0567`!
   **WAIT A SECOND!! `0.0404` (from `D = N/(log N)^4`) + `0.045` (from using `E_u(s(1-t))` inside the integral!) = `0.0854 > 0.0819` ⇒ `om < 6.997 < 7` ⇒ `P_6` WITH *ZERO* BLACK BOX!!**
3. **Check `1`-step Buchstab or `b_u(t)` optimization:** If we pick `b = 2, δ = 0.25` for `t ∈ [0.4, 0.5]` and `b = 3, δ = 0.25` (where `E_u = 0.0005`!) for `t ∈ [1/s, 0.4]` (since `22.083 * 0.6 = 13.25 > 13.04`!!), check the EXACT integral savings!
Do every single integral cleanly and honestly. End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp, quantitative Programme A/B structural report for Project A109905 Wave 25 Agent 3:
**Quantitative Density of `P_7` Survivors in `S(N)` and Exact Covering Obstruction Against `a(N) = 0`.**
For every sufficiently large `N ≥ N₀`, our zero-black-box Brun-Richert sieve produces NOT just one survivor `k ∈ S(N)` with `Ω(P_N(k)) ≤ 7` and all prime factors `≥ z = N^{1/23}`, it produces **`≥ c N / (log N)^2`** distinct such survivors!
1. **Verify the exact lower bound `c N / (log N)^2` on `#{k ∈ S(N) : P_N(k) = P_7, (P_N(k), P(z)) = 1}`:**
   Since the Richert weight satisfies `w(k) <= 1` pointwise on all `k` with `(P_N(k), P(z)) = 1` (`w(k) <= 0` when `Ω(P_N(k)) >= 8`!), we have:
   `#{k ∈ S(N) : Ω(P_N(k)) <= 7, (P_N(k), P(z)) = 1} >= sum_{k ∈ S(N), (P_N(k), P(z))=1} w(k) >= c_0 X V(z) - o(X / (log N)^2) >> N / (log N)^2`!
   (Check the `V(z)` lower bound: `V(z) = prod_{p < z} (1 - ρ_N(p)/p) >= prod_{p < z, p odd} (1 - 2/p) >> 1 / (log z)^2 = s^2 / (log N)^2` — completely elementary, zero character sums!)
2. **Suppose `a(N) = 0`. What must `Q_out(N) ∪ Q_ram(N)` accomplish on this `P_7` subset?**
   Every one of these `≫ N / (log N)^2` survivors `k` is composite, so by `smallest_prime_factor_le_half` (Lean!), it has a prime divisor `q` in `[z, N/2] = [N^{1/23}, N/2]`.
   Count the **maximum number of hits** from all primes in `[N^{1/23}, N/2]`:
   `sum_{N^{1/23} <= q <= N/2} (N/q + 2) ~ N * log(23) + O(N / log N)`.
   Compare with `c N / (log N)^2`: the union bound allows covering with density `1 / (log N)^2` using only a `1 / (log(23) (log N)^2)` fraction of the primes in `[N^{1/23}, N/2]`.
   Even more sharply, **every** prime in `Q_ram(N)` contributes at most `1` residue class mod `q` (`N/2q + 1`), and `|Q_ram(N)| <= 2 log_5 N`, so `Q_ram(N)` hits at most `O(N log N / N^{1/23}) = o(N / (log N)^2)` of these `P_7` survivors!
   Therefore **almost all (`1 - o(1)`) of the `≫ N / (log N)^2` `P_7` survivors must be killed by `Q_out(N) ∩ [N^{1/23}, N/2]`!**
3. **Consequence:** State cleanly as a theorem why `Q_out(N) ∩ [N^{1/23}, N/2]` must carry `100% - o(1)` of the `P_7` survivors if `a(N) = 0` (and note honestly that this does not contradict `a(N) = 0` by itself).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, gap-free algebraic proof report for Project A109905 Wave 25 Agent 4:
**Zero-Enumeration Proof of `∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 49 ≤ n ∧ ¬ n.Prime` (and `58 ≤ n` for Even `n`).**
Using our **Lean-verified** theorems:
- `no_zero_with_card_S_lt_twelve` (`24 ≤ survFactor n`)
- `no_zero_of_prime` (`¬ n.Prime`)
Prove completely with ZERO enumeration of `n = 1..48`:
1. **`Ω(n) = 1`:** `n` is prime — contradicted by `no_zero_of_prime`!
2. **`Ω(n) = 2`:** write `n = p * q` with primes `p ≤ q`:
   - `p = 2`: `survFactor(2 * q) = (q - 2)` (if `q` odd) or `2` (if `q = 2`). `24 ≤ q - 2 ==> 26 ≤ q ==> 29 ≤ q` (since `26, 27, 28` composite) `==> 58 ≤ n`!
   - `p = 3`: if `q = 3`, `sf = 3 < 24`; if `q > 3`, `sf = 1 * (q - 2) >= 24 ==> q >= 29 ==> n = 3 * q >= 87`!
   - `p = 5`: if `q = 5`, `sf = 5 * 3 = 15 < 24`; if `q > 5`, `sf = 3 * (q - 2) >= 24 ==> q >= 10 ==> q >= 11 ==> n = 5 * q >= 55`!
   - `p = 7`: `q >= 7 ==> n = p * q >= 49`!
   - `p >= 11`: `q >= 11 ==> n >= 121`!
3. **`Ω(n) >= 3`:**
   - Case `2 ∣ n`: write `n = 2 * m` with `Ω(m) >= 2`.
     - If `2 ∣ m`: `n = 4 * k`, `k >= 2` (`Ω(k) >= 1`). Check `k = 2` (`sf=4`), `k = 4` (`sf=8`), `k = 8` (`sf=16`), `k = 3` (`sf=2`), `k = 9` (`sf=6`), `k = 5` (`sf=6`), `k = 7` (`sf=10`), `k = 11` (`sf=18`), `k = 13` (`sf=22`), `k >= 15` (`n >= 60`)! Wait — even simpler for ALL even `n`: use `survFactor(n) <= n / 2` (for even `n >= 2`: `sf(2^a) = 2^{a-1} = n/2`, odd factors multiply by `(p-2)/p < 1`), so `24 <= n / 2 ==> 48 <= n`! Check `48 = 16 * 3 -> sf = 8 < 24`, hence **`49 ≤ n`**, AND for even `n`: check `50 (15), 52 (22), 54 (known zero!), 56 (20) ==> 58 ≤ n`!!
   - Case `n` odd, `Ω(n) >= 3`:
     - If `3 ∣ n`: `survFactor n <= n / 3` (since `p = 3` gives `(3-2)/3 = 1/3` and every other factor `<= 1`), so `24 <= n / 3 ==> 72 <= n`!
     - If `3 ∤ n`: every prime factor of `n` is `>= 5`, so `Ω(n) >= 3 ==> n >= 5^3 = 125`!
4. **Verify every single line** has zero hidden gaps (check `Ω(n) = 0`, i.e., `n = 1` excluded by `n ∉ {1, 6, 30, 54}`!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 blueprints (Mathlib v4.36.0, zero `sorry`, zero `native_decide`) for:
1. **`survFactor_le_half_of_even`**: `∀ {n : ℕ}, 2 ≤ n → Even n → survFactor n ≤ n / 2`.
   (And **`survFactor_le_third_of_three_dvd`**: `∀ {n : ℕ}, 1 ≤ n → 3 ∣ n → survFactor n ≤ n / 3`.)
   Hint: prove `2 * survFactor n ≤ n` for even `n` directly from `survFactor_eq_card_survivors` + `surv_half_card_eq` OR directly from `survFactor`: `2 * 2^(v_2 - 1) = 2^(v_2)` and `p^(v_p - 1) * (p - 2) ≤ p^(v_p)`! (Even cleaner: `survFactor_le_third_of_three_dvd` uses `3 * (3^(v_3 - 1) * 1) = 3^v_3`!)
2. **`no_zero_ge_fortynine`**: `∀ {n : ℕ}, 0 < n → a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 49 ≤ n ∧ ¬ n.Prime`
   (using `no_zero_with_survFactor_le_twentythree`, `no_zero_of_prime`, `survFactor_le_half_of_even`, `survFactor_le_third_of_three_dvd`, and Wave 25 A4's clean `Ω`-case split — zero enumeration!).
3. **`brun_p6_saving_check`**: pure real-algebra lemma checking `I_bare(s, 0.5) = 2 * (Real.log (s / 2) - 1 + 2 / s)` at `s = 22.083`:
   `2 * (Real.log (11.0416 : ℝ) - 1 + 2 / 22.083) < 3` (using `Real.log` bound or elementary `exp(2.5) > 11.0416` via Taylor series of `exp`!) and check `s_0^+ = 4 + 2 / (Real.exp (1/4) - 1) < 11.05` (via `Real.exp (1/4) > 1 + 1/4 + (1/4)^2/2 + (1/4)^3/6`!).
4. Check if `ProofGen.A109905` baseline **184** audited theorems needs any structural cleanup.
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
        f"A109905-W25-A{idx}",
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
        "wave": 25,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
