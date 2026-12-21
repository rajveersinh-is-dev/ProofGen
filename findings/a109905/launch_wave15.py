"""Launch Wave 15: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_015"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, proof-driven Markdown report for Project A109905 Wave 15 Agent 1:
**Real Quadratic Field `K = Q(sqrt(N^2+4))`, Norm Forms, Genus Theory, and Structural Obstructions to `a(N) = 0`.**
We have `P_N(k) = k(N-k)+1` for `1 <= k <= floor(N/2)`, with `4 P_N(k) = (N^2 + 4) - (N - 2k)^2`, and fundamental unit `eps = (N + sqrt(N^2+4))/2` of norm `-1`, so `P_N(k) = -N_{K/Q}(k - eps)`.
(Remember exact verified zeros: `S(6) = []`, `S(30) = [12]` (`P_30(12)=7*31`), `S(54) = [6,12,18,24]` (`min_fac={6:17,12:5,18:11,24:7}`).)
Investigate rigorously:
1. **Converse-Rabinowitsch / non-inert norm structure:** If `a(N) = 0`, then for every `k in [1, floor(N/2)]`, the algebraic integer `k - eps` in `O_K` has composite norm `|N(k-eps)| = P_N(k) <= N^2/4 + 1`. Does `a(N) = 0` force a **lower bound** on the class number `h(D)` or on the least norm of a non-principal split prime ideal? (Check carefully: since `N(eps) = -1`, narrow class group equals ordinary class group `Cl+(K) = Cl(K)`, and genus theory tells us `2^{omega(D_0) - 1} | h(D)` where `D_0` is the fundamental discriminant!)
2. **Exact prime-factor norm representation:** Every odd prime `q | P_N(k)` with `q nmid D` splits in `K` (`(D/q) = +1`). When is a split prime ideal `q_frak` above `q` principal with a generator of the form `k - eps` (trace `2k - N in [-N+2, 0]`)? Prove the exact necessary and sufficient condition in terms of the lattice `Z + Z*eps` (`q = |a^2 + aNb - b^2|` with `b = +-1`, wait — check the exact sign of `N(a - b*eps)`!).
3. **Test `h(D) = 1` vs `a(N) = 0`:** Check honestly whether `h(D) = 1` forbids `a(N) = 0` for large `N`, OR whether an irreducible element `pi` of norm `q` can have `|b| >= 2` for all associates `pi * eps^m` (giving a clear gap!). Note every claim as `PROVED`, `CANDIDATE`, or `OPEN`.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, sharp Markdown proof for Project A109905 Wave 15 Agent 2:
**Final Analytic Assembly Linking Lean-Verified `brun_weighted_multi_block_error_le` to `Theorem J2-Brun` (`g_2(M; A) <= K r^{11} (log r)^{14}`).**
In ProofGen we have ALREADY **Lean-verified** (zero `sorry`, standard axioms only):
- `brun_weighted_multi_block_error_le`:
  `0 <= prod_{q in U} (1 - p q) - sum_{T subset U, chi^-(T)} (-1)^{|T|} w(T) <= sum_{j : Fin J} V_gt j * (S_j^{T_j} / T_j!)`
  where `U = bigcup_{i < J} P_i`, `P_i` pairwise disjoint, `0 <= p q <= 1`, `b >= 1`, `T_j = 2b + 2j`, `X_j = sum_{q in P_j} p q`, `S_j = sum_{i <= j} X_i`, `V_gt j = prod_{i > j} prod_{q in P_i} (1 - p q)`.
- `brun_s0_bound_rational` (`s_0 <= 91/9 < 11`), `tau_eq_two_pow_card_primeFactors_of_squarefree`, `interval_block_rem_abs_le`, `effective_small_r_bound_ineq`.
Now carefully check the **exact block ordering** and close EVERY remaining analytic inequality:
1. **Block ordering subtlety!** `P_0` is the **TOP** block (largest primes `[z_1, z_0)`), ..., `P_{J-1}` is the **BOTTOM** block (smallest primes `[C_1, z_{J-1})`). Then `V_gt j = prod_{i > j} prod_{q in P_i} (1 - p q) = V(z_{j+1})`. Dividing the error by `V(U) = prod_{i=0}^{J-1} prod_{q in P_i} (1 - p q)` gives:
     `E_total / V(U) <= sum_{j=0}^{J-1} (prod_{i <= j} prod_{q in P_i} (1 - p q)^{-1}) * (S_j^{T_j} / T_j!)`.
2. **Exact inequality for `(1 - p q)^{-1}` when `p q = 2/q`:**
   For `q >= 5`, `p q <= 2/5`. Prove cleanly `(1 - x)^{-1} <= exp(x / (1 - x)) <= exp(2x)` for all `0 <= x <= 1/2`! Hence `prod_{i <= j} prod_{q in P_i} (1 - p q)^{-1} <= exp(2 * S_j)`! (WAIT: check the **exact constant** in the exponent! If `q >= C_1` with `C_1 >= 11`, then `p q <= 2/11`, so `(1 - x)^{-1} <= exp((11/9) x)` — check whether `exp(2 S_j)` vs `exp((1+eps) S_j)` changes the geometric convergence ratio at `(b, delta) = (2, 0.25)`!)
3. **Compute the exact convergence test** using Stirling `n! >= (n/e)^n` on `exp(c * S_j) * S_j^{T_j} / T_j!` with `S_j <= (j+1)*delta`, `T_j = 2b + 2j`! Specifically, check the asymptotic ratio as `j -> inf` of `(exp(c * delta) * (e * delta / 2))^2`! (At `delta = 0.25, c = 1.01`: `e * delta / 2 = 0.3398`, `exp(0.2525) = 1.2872`, product = `0.4374`, squared = `0.1913 < 1`!! CHECK with `c = 2` vs `c = 1 + eps`!)
4. **Close the remainder term** `|sum_{T, chi^-(T)} (-1)^{|T|} r_T| <= sum_{d <= D, chi^-(d)} tau(d) <= D * (log D + 1)` and verify `D = z^{s_0}` with `s_0 <= 91/9 < 11` gives `g_2(M; A) <= K r^{11} (log r)^{14}` unconditionally!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, brutally honest analytic number theory report for Project A109905 Wave 15 Agent 3:
**Effective Positive Density (`Theorem PD-Effective`): Closing the `T < q' <= X^{1/2}` Gap Beyond `q_1' = 1`.**
Recall what is ALREADY verified in ProofGen:
- `chi4_pair_pos` & `chi8_quad_pos` (**Lean-verified!**): `L(s, chi_4) > 0` and `L(s, chi_8) > 0` for all `s > 0`, completely eliminating `q_1' = 1` (i.e., `q_1 in {1, 2, 4, 8}`).
- `effective_omission_cost_le_two` (**Lean-verified!**): omitting one odd prime `p* | q_1'` from `P(z)` and forcing `k = 2m` with `p* nmid m` excludes `q_1` from all moduli `k_1 d` at density cost `<= 2`.
- `Theorem PD-1D-BV` achieves global density `>= 1/4 = 25.0%` **ineffectively** (due to Siegel's theorem in BV).
Now examine **precisely** how to make `#{n <= X : a(n) > 0} >= c X` hold for ALL `X >= X_0` with an **explicitly computable** `X_0`:
1. **The two regimes for the exceptional modulus `q_1 <= Q = X^{1/2}/(log X)^B`:**
   - Recall Landau–Page: there is at most ONE primitive real character `chi_1 (mod q_1)` with `q_1 <= T` having a real zero `beta_1 > 1 - c_0 / log T` (with computable `c_0 > 0`).
   - Using `Q_1 = 2`, `k = 2m`, `p* nmid m`, `p* not in P(z)`, we exclude ALL multiples of `q_1` from the BV moduli `k_1 d`.
   - What happens for **large** `q_1` with `T < q_1 <= X^{1/2}`? Notice that for `T = (log X)^{A_0}` (say `A_0 = 2B + 10`), the **standard effective zero-free region + Siegel–Walfisz**? No — if a real zero `beta_1` exists at `q_1 in (T, X^{1/2}]`, you can handle it by **either**:
     (a) **Removing multiples of `q_1`** directly from the sieve moduli `d <= D` (WAIT: if `q_1 > T = (log X)^{A_0}`, the density cost of omitting one prime factor `p* | q_1` is at most `(1 - 1/p*)^{-1} <= 2`! **Even better**: there is AT MOST ONE exceptional modulus `q_1 <= X^{1/2}` by Landau–Page applied to `T_max = X^{1/2}`!!), OR
     (b) Checking whether `p* | q_1` could divide `Q_r = P_r#` (if `q_1` has ALL its odd prime factors `<= p_r` AND `q_1` is squarefree, then `q_1 | 2 Q_r`! Wait: `q_1` is a primitive real conductor, so `q_1' | Q_r` is only possible if `q_1 <= 2 Q_r <= exp(2 p_r)` — which is **CONSTANT** in `X`, so `q_1' | Q_r` is handled by **replacing `Q_r` by `Q_r / p*`**, losing at most a factor of `1 - 1/(p*-1)`!!).
   **WAIT A SECOND!** Check if Landau–Page applied to `T_max = X^{1/2}` (with `c_0 / log(X^{1/2}) = 2 c_0 / log X`) is **strong enough** for the effective BV error term `E(X, Q) = O(X / (log X)^A)` (with NO `c_0`-gap! Wait: `X^{beta_1 - 1} = exp(-c_0)` is only a constant, NOT `(log X)^{-A}` — that's why you use **Gallagher / Deuring–Heilbronn**!).
2. **State honestly** the exact chain of theorems needed (Landau–Page + Deuring–Heilbronn repulsion + effective Linnik-type zero-density BV, e.g., **Bombieri / Gallagher / Heath-Brown / Pintz**), marking every exact citation `PROVED` vs `CANDIDATE` vs `CITATION_GAP`.
3. Verify the exact density surviving the `p*`-omission (does it preserve `>= 1/8 = 12.5%` or `>= 1/4 = 25.0%`?).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 15 Agent 4:
**Exact CRT-Entropy & Conic Freedom Analysis for Programme B (Constructive Covering).**
Fix `N` even with `P_r# | N` (so `Q_in` covers `2` and all odd `p <= p_r`). For any odd prime `q > p_r`:
  `q | P_N(k)  <==>  (2k - N)^2 == N^2 + 4 (mod q)`.
1. **Exact conic count (PROVED!):** Prove that for every odd prime `q >= 5` and every `r in Z/qZ`, the number of `N in Z/qZ` such that `N^2 + 4 == r^2 (mod q)` is:
   - `2` if `r^2 - 4` is a nonzero square mod `q`,
   - `1` if `r^2 == 4 (mod q)` (i.e. `r == +-2`, giving `N == 0 (mod q)` which is `Q_in`, NOT `Q_out`!),
   - `0` otherwise.
   Equivalently, `{(N, r) in (Z/qZ)^2 : N^2 - r^2 = -4}` has **exact size `q - 1`** (bijection `u = N - r, v = N + r`, `u * v = -4`), so the number of **nonzero** attainable unordered pairs `{+-r}` with `N nmid 0 (mod q)` is **`(q - 3)/2` if `(-1/q) = +1`? CHECK CAREFULLY!** (Wait: `r = 0` has `N^2 = -4`, which has `2` solutions if `q == 1 (mod 4)` and `0` if `q == 3 (mod 4)`! Total `q - 1` minus `(N = 0: 2 solutions (0, +-2))` minus `(r = 0: 1 + (-1/q) solutions)` divided by `4` gives `((q - 4 - (-1/q)) / 4)` unordered pairs `{+-r}` with `N != 0, r != 0`, PLUS `1` ramified choice `r = 0` if `q == 1 (mod 4)` — CHECK exact formula for `q = 5, 7, 11, 13`!)
2. **Exact CRT prescription limit:** By CRT across distinct odd primes `q in (p_r, Y]`, we can independently prescribe `N (mod q)` to hit ANY attainable pair `+-r_q`, which shifts the two killed residue classes `k == (N +- r_q)/2 (mod q)` on the interval `[1, floor(N/2)]`!
   **However**, the CRT modulus is `M_Y = prod_{q <= Y} q = exp((1 + o(1)) Y)`. For `N <= X` (so `M_Y <= X`), this restricts `Y <= (1 + o(1)) log X`!
3. **Exact interval-covering deficiency for `q <= Y`:** Even if we could pick `2` **completely arbitrary** residue classes mod `q` for every `q <= Y` (strictly stronger than A109905's conic constraint!), how many integers in `[1, floor(N/2)]` remain uncovered?
   Compute rigorously: by CRT/Brun/Selberg sieve on `[1, floor(N/2)]` with `Y = (1+o(1)) log N`, the number of uncovered integers is at least `c * N / (log Y)^2 = c * N / (loglog N)^2` (wait: check whether `D = N^{1/2}` permits `Y = log N` with `s = log(N^{1/2}) / log(log N) ~ (1/2) log N / loglog N -> inf`!! **YES!!** Because `Y ~ log N` is **TINY** compared to `N^{1/2}` — the fundamental lemma of the sieve gives an **exact asymptotic** `(1 + o(1)) (N/2) prod_{q <= Y} (1 - 2/q) ~ c N / (loglog N)^2`, **WITH ZERO ERROR**!!).
4. **Consequence:** Prove rigorously that NO CRT prescription of primes `q <= (1 + o(1)) log N` (even optimally chosen!) can cover more than `(1 - c/(loglog N)^2)` of `[1, floor(N/2)]`! Any additional zero `N > 54` MUST rely on **unprescribed** primes `q > log N` covering `Omega(N / (loglog N)^2)` survivors.
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `conic_mod_prime_card`: for any odd prime `q` (`Fact q.Prime`, `hq : 2 < q`) and `c : ZMod q` with `hc : c != 0`, prove:
   `((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun p => p.1 ^ 2 - p.2 ^ 2 = c)).card = q - 1`.
   (Use the bijection `(x, y) ↦ (x - y, x + y)` with inverse `(u, v) ↦ ((u + v) * (2 : ZMod q)⁻¹, (v - u) * (2 : ZMod q)⁻¹)`, mapping to `{(u, v) | u * v = c}` which is in bijection with `{u : ZMod q | u != 0}` via `u ↦ (u, c * u⁻¹)`!)
2. `inv_one_sub_le_exp_two_mul`: for all `x : ℝ` with `0 ≤ x` and `x ≤ 1 / 2`, prove:
   `(1 - x)⁻¹ ≤ Real.exp (2 * x)`.
   (Use `1 + 2 * x ≤ Real.exp (2 * x)` via `Real.add_one_le_exp`, and show `(1 - x) * (1 + 2 * x) = 1 + x * (1 - 2 * x) ≥ 1`!)
3. `survivors_ge_div_of_window_cover`: for any `N W : ℕ` with `0 < W` and any predicate `hit : ℕ → Prop` such that every window `Icc (a + 1) (a + W)` contains some `k` with `¬ hit k`:
   prove `((Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k)).card ≥ (N / 2) / W`.
   (Partition `Finset.range ((N / 2) / W)` into disjoint windows `a = j * W`, map each `j` to a chosen survivor `k_j ∈ Icc (j * W + 1) (j * W + W)` using `Classical.choose`, and show `k_j` is injective because `j * W < k_j ≤ (j + 1) * W`!)
4. `chi4_partial_sum_pos` and `chi8_partial_sum_pos`: given `chi4_pair_pos` and `chi8_quad_pos`, prove for all `s : ℝ` (`0 < s`) and `m : ℕ` (`0 < m`):
   `0 < ∑ k ∈ Finset.range m, (((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s))`
   and the exact analogous `chi8_partial_sum_pos`.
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
        f"A109905-W15-A{idx}",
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
        "wave": 15,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
