"""Launch Wave 26: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_026"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **publication-ready, gap-free** proof assembly for Project A109905 Wave 26 Agent 1:
**Theorem P6-Brun-Richert: Unconditional Uniform-in-`N` `P_6` Inside `S(N)` (Zero Black Box).**
Statement: *There exist absolute constants `N_0` and `c > 0` such that for every integer `N >= N_0`, there are at least `c N / (log N)^2` distinct `k in S(N)` (`1 <= k <= floor(N/2)`, `gcd(P_N(k), N) = 1`) such that every prime factor of `P_N(k)` exceeds `z = D^{1/22}` (where `D = N / (log N)^4`) and `Omega(P_N(k)) <= 6`.*
Assemble EVERY step cleanly, explicitly closing ALL W25 A1 audit points:
1. **Peeling `p < C_1`:** Choose `C_1 >= 50` an absolute constant so that (a) for all `p >= C_1`, `(1 - 2/p)^{-1} <= exp(1.05 * 2/p)` (`c = 1.05`), and (b) explicit Mertens ensures `sum_{z_{j+1} <= p < z_j} 2/p <= 2*delta + 0.01` (`eta = 0.01`) on every block down to `C_1`. Put `P_0 = prod_{p < C_1} p = O(1)` (fixed!). Notice: `P_0 * D * log D = O_{C_1}(N / (log N)^3) = o(X / (log N)^2)` AND for the `p`-slice remainder sum `sum_{z <= p < y} (1 - log p / log y) P_0 (D/p) log D << P_0 (N / (log N)^3) loglog N = o(X / (log N)^2)`!
2. **Exact `rho_N(p^2)` closure:** `4 P_N(k) = (N^2 + 4) - (N - 2k)^2`.
   - If `p ∤ N^2 + 4` (odd `p`): Hensel lifts each of `<= 2` simple roots uniquely mod `p^2`, so `rho_N(p^2) <= 2`.
   - If `p || N^2 + 4`: `p^2 | P_N(k) ==> p | N - 2k ==> p^2 | (N - 2k)^2 ==> p^2 | N^2 + 4`, contradiction! So `rho_N(p^2) = 0`.
   - If `p^2 | N^2 + 4`: at most `X/p + 1` hits; since `sum_{p >= z, p^2 | N^2+4} 1 <= log(N^2+4) / (2 log z) = O(1)`, total contribution is `O(X / z) = o(X / (log N)^2)`.
3. **2-Piece Brun Certificate (`s = 22, alpha = 0.50, lambda = 2.99`):**
   - Piece 1 (`t in [1/22, 0.4072]`): `b_1 = 3, delta_1 = 0.25`, `s_0^+ = 13.042 <= 22*(1 - 0.4072)`, `E_1 <= 0.00079`.
   - Piece 2 (`t in [0.4072, 0.50]`): `b_2 = 2, delta_2 = 0.255`, `s_0^+ = 10.886 <= 11.00`, `E_2 <= 0.03681`.
   - Lower sieve (`s = 22`): `b_f = 6, delta_f = 0.25`, `s_0^+ = 19.042 <= 22`, `E_f <= 1.81e-8`.
   - `I_1 = 2.93820`, `I_2 = 0.03941`, `I_eff = (1+E_1)I_1 + (1+E_2)I_2 = 2.98138`, `lam_min = 2.98138 < 2.99`.
   - Hence `Omega(P_N(k)) < 2.99 + 4.0000 + o(1) < 7 ==> Omega <= 6`!
4. **Non-survivor deletion (`card_non_survivor_dvd_ge_z_le`):** `|E_N| <= (log N / log z)(N/z + 2) = o(N / (log N)^2)`.
5. **Flag ANY remaining subtlety** (e.g., exact Mertens error bound constant for `C_1`, `2*(1+0.01)` in `w(k)` lower bound when swapping `p`-sum, `e >= 3` prime powers).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp analytic sieve report for Project A109905 Wave 26 Agent 2:
**Can Zero-Black-Box Combinatorial Sieves Push Uniform-in-`N` `P_6` Down to `P_5`?**
We just established zero-black-box uniform-in-`N` `P_6` inside `S(N)` (`s = 22, alpha = 0.50, D = N / (log N)^4`, `om = 6.98138 < 7`).
To reach **`P_5`**, we need `om < 6.0` (saving **nearly a full `1.0`** below `6.981`!).
1. **Check the theoretical ceiling of plain Richert weights `w(k) = 1 - (1/lambda) sum_{z <= p < y} (1 - log p / log y)` at `D = N / (log N)^4`, `M = N^2 / 4` (`u = 2 + o(1)`):**
   Even if `f_2 = F_2 = 1` EXACTLY (the impossibly strong limit `E_u = E_f = 0`!), the bare value is:
   `om_ideal(s, alpha) = 2 * (log(s * alpha) - 1 + 1 / (s * alpha)) + 2 / alpha`.
   Optimize `om_ideal(s, alpha)` over `alpha in (0, 1]` and `s * (1 - alpha) >= beta_2 ≈ 4.2665` (for DHR) or `>= 10.5` (for Brun `b=2`):
   - At Brun `s' = 10.5`: `alpha = 0.50, s = 21 ==> om_ideal = 2.893 + 4.000 = 6.893` (IMPOSSIBLE to beat `6.0`!).
   - At Brun `s' = 10.5`: `alpha = 0.70, s = 35 ==> s*alpha = 24.5, 2*(ln 24.5 - 1 + 1/24.5) = 4.479, 2/0.7 = 2.857 ==> om_ideal = 7.336` (WORSE!).
   - **Check DHR `beta_2 ≈ 4.2665`:** `alpha = 0.50, s = 8.533 ==> s*alpha = 4.267, 2*(ln 4.267 - 1 + 1/4.267) = 1.370, 2/0.5 = 4.000 ==> om_ideal = 5.370` (YES, `P_5` is theoretically open if DHR `R` is small enough!).
2. **Prove cleanly:** With **zero-black-box Brun** (`s' >= 10.5`), plain Richert weights CANNOT reach `P_5` (global minimum `om_ideal ≈ 6.86` at `alpha ≈ 0.52`). Reaching `P_5` uniformly in `N` requires EITHER (a) cited DHR `f_2, F_2` with `s' ~ 4.5–5.5`, OR (b) Greaves's / Kuhn's sharper weighted sieve (check if Greaves saves `>= 0.9` at `s' = 10.5`!).
3. **Verify the exact `om_ideal` derivative in `alpha`** (`s = s' / (1 - alpha)`).
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Programme A/B comparison report for Project A109905 Wave 26 Agent 3:
**Elementary `|Q_out(N) ∩ [N^{1/22}, N/2]|` Lower Bound From `P_6` vs `Theorem J2-Brun` & `Theorem J2`.**
From our zero-black-box `P_6` theorem (`|H_6| >= c N / (log N)^2`, `z = D^{1/22}`, `Q_ram` hits `o(N / (log N)^2)`):
If `a(N) = 0`, then `Q_out^* := Q_out(N) ∩ [z, N/2]` must cover `(1 - o(1)) c N / (log N)^2` distinct elements of `H_6`.
1. **Derive the exact elementary harmonic-sum lower bound:**
   Since each `q in Q_out^*` hits at most `N / q + 2` elements of `H_6`,
   `sum_{q in Q_out^*} (N / q + 2) >= (1 - o(1)) c N / (log N)^2`,
   hence **`sum_{q in Q_out^*} 1 / q >= (1 - o(1)) c / (log N)^2`** (since `2 |Q_out^*| <= 2 pi(N/2) << N / log N`, WAIT — CHECK `2 |Q_out^*| / N`: that's `O(1 / log N)`, which is **LARGER** than `1 / (log N)^2`!! WHOA! Good check: instead split at `q <= N^{1/2}` vs `q > N^{1/2}`, or note each `q <= N/2` hits `<= 2 * (N/(2q) + 1) <= 3 N / q`!! CHECK: `N / q >= 2` for ALL `q <= N/2`!! SO `N / q + 2 <= 2 N / q` FOR ALL `q <= N/2`!!).
   **CHECK THAT:** For `q <= N/2`, `2 <= N / q`, so `N / q + 2 <= 2 N / q`! Therefore:
   **`sum_{q in Q_out^*} 1 / q >= (1 - o(1)) (c / 2) / (log N)^2`** (100% rigorous, zero `+2` blowup!).
2. **Deduce the cardinality bound:** Since `1 / q <= 1 / z`,
   **`|Q_out^*| >= (1 - o(1)) (c / 2) z / (log N)^2 >> N^{1/22} / (log N)^{24/11}`**!
3. **Compare side-by-side in a clean table:**
   - Elementary `P_6` bound (ZERO `J2`, ZERO character sums): `|Q_out ∩ [z, N/2]| >> N^{1/22} / (log N)^{24/11}` AND `sum 1/q >> 1/(log N)^2`.
   - `Theorem J2-Brun` (Waves 8–15, zero black box): `|Q_out| >> N^{1/11} / (log N)^{14/11}` (`max Q_out >> N^{1/11}/(log N)^{3/11}`).
   - `Theorem J2` (Wave 4, cited DHR `f_2(5) > 0`): `|Q_out| >> N^{1/5} / (log N)^{8/5}`.
   - Explain cleanly the **exact** advantage of `P_6`: it forces `Q_out` primes specifically inside **`[N^{1/22}, N/2]`** (not merely `Q_out` at arbitrary scale!).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp combinatorial/graph-theoretic Programme B report for Project A109905 Wave 26 Agent 4:
**Bipartite Incidence Graph Between `P_6` Survivors `S_6(N)` and Covering Primes `Q_out^*(N)`.**
For any sufficiently large `N` with `a(N) = 0`, define the bipartite graph `G_N = (L, R, E)` where:
- `L = H_6 = {k in S(N) : Omega(P_N(k)) <= 6, (P_N(k), P(z)) = 1}` (size `>= c N / (log N)^2`, `z = D^{1/22}`).
- `R = Q_out(N) ∩ [z, N/2]` (wait: drop the `o(1)` fraction of `L` hit by `Q_ram(N)` so every `k in L'` has `deg(k) >= 1`!).
- Edge `(k, q) in E <==> q | P_N(k)`.
1. **Exact degree bounds:**
   - Left degree: `1 <= deg(k) <= 6` for every `k in L'` (since `Omega(P_N(k)) <= 6` and `a(N) = 0` forces a prime divisor `<= N/2`!).
   - Right degree: `deg(q) <= 2 N / q` for every `q in R` (since `q <= N/2 ==> N/q + 2 <= 2 N / q`!).
   - Double counting: `|L'| <= |E| <= 6 |L'|`, and `|E| = sum_{q in R} deg(q) <= 2 N sum_{q in R} 1/q`.
2. **Test whether bipartite expansion / Hall's theorem / edge density gives ANY contradiction with `a(N) = 0`:**
   - Total edges: `|E| ~ (c' N / (log N)^2)` (`1` to `6` times `|L'|`).
   - Available capacity if `R` contains ALL primes in `[z, N/2]` with `chi_D(q) = +1`: `sum_{q in R} deg(q) ~ N * log(11)` (`(1/2) * 2 * log(22) = log 22`? Check `2 * (1/2) * log 22 = log 22 ≈ 3.09`!).
   - Even restricting to `q in [N^{1/22}, N^{1/2}]`, the capacity is `Theta(N)`, vastly exceeding `6 |L'| = Theta(N / (log N)^2)`.
3. **Give a brutally honest verdict:** Prove cleanly why NO purely degree-based / Hall-type argument on `G_N` can refute `a(N) = 0`, AND identify the **exact missing graph property** (e.g., pairwise intersection `|N(q_1) ∩ N(q_2)|` is `O(N/(q_1 q_2))`, yet that only helps if `|R|` is forced tiny — which `Horn I-bis` does for `Q_in ∪ Q_ram`, NOT for `Q_out`!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for:
1. **`not_dvd_P_sq_of_ram_simple`**: closing Wave 25 A1's `rho_N(p^2)` gap in Lean 4!
   For any odd prime `p` (`p ≠ 2`) and `N, k : ℕ` (`k ≤ N`):
   if `p ∣ N ^ 2 + 4` and `¬ p ^ 2 ∣ N ^ 2 + 4`, then `¬ p ^ 2 ∣ P N k`!
   (Proof outline: `4 * P N k = (N^2 + 4) - (N - 2*k)^2` in `ℤ`; if `p^2 ∣ P N k`, then `p ∣ N^2 + 4` and `p ∣ 4 * P N k` imply `p ∣ (N - 2*k)^2`, hence `p ∣ N - 2*k` since `p.Prime`, hence `p^2 ∣ (N - 2*k)^2`, hence `p^2 ∣ N^2 + 4`, contradiction!)
2. **`card_hit_le_sum_inv_bound`**: exact Wave 26 A3 harmonic-sum covering lemma!
   For any `N z : ℕ` (`2 ≤ z`), `Q : Finset ℕ` (`∀ q ∈ Q, q.Prime ∧ z ≤ q ∧ q ≤ N / 2`), and `H : Finset ℕ` (`H ⊆ Finset.Icc 1 (N / 2)`):
   if `∀ k ∈ H, ∃ q ∈ Q, q ∣ P N k` and every `q ∈ Q` satisfies the two-root condition, then:
   `(H.card : ℝ) ≤ 2 * (N : ℝ) * ∑ q ∈ Q, (1 : ℝ) / q` (AND `H.card ≤ Q.card * (2 * (N / z))` — wait: check `N / q + 2 ≤ 2 * (N / q)`! At `q = N/2`: `N / q = 2`, `2 + 2 = 4 = 2 * 2`, EXACT! At `q = N/2 - 1`: `N / q = 2`, `2 + 2 = 4 = 2 * 2`, EXACT! Since `q ≤ N / 2 ==> 2 ≤ N / q ==> N / q + 2 ≤ 2 * (N / q) ≤ 2 * N / q`!).
3. **`brun_p6_piecewise_numeric`**: exact real-algebra Lean 4 check of the 2-piece `P_6` bound (`s = 22, t_sp = 0.4072`):
   `1.0008 * (2 * (Real.log (22 * 0.4072) - 4 * 0.4072 + 4 / 22)) + 1.0369 * (2 * (Real.log (0.5 / 0.4072) - 2 * (0.5 - 0.4072))) < 2.99`
   (Give explicit rational Taylor bounds for both `Real.log` terms — check `22 * 0.4072 = 8.9584 < e^{2.2}` and `0.5 / 0.4072 < e^{0.21}`!).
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
        f"A109905-W26-A{idx}",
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
        "wave": 26,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
