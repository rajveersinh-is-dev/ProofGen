"""Launch Wave 21: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_021"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 21 Agent 1:
**Cyclotomic & Zsigmondy Ramification Theorem for `N_t = 2 * 3^{2t+1}` (and General `2 * p^{2t+1}`).**
For `N_t = 2 * 3^{2t+1}`, we have `N_t^2 + 4 = 4 * (3^{4t+2} + 1)`.
Note the exact prime factorizations:
- `t=0` (`2t+1=1`): `3^2+1 = 2 * 5`
- `t=1` (`2t+1=3`): `3^6+1 = 2 * 5 * 73`
- `t=2` (`2t+1=5`): `3^{10}+1 = 2 * 5^2 * 1181`
- `t=3` (`2t+1=7`): `3^{14}+1 = 2 * 5 * 29 * 16493`
- `t=4` (`2t+1=9`): `3^{18}+1 = 2 * 5 * 73 * 530713`
- `t=5` (`2t+1=11`): `3^{22}+1 = 2 * 5 * 5501 * 570461`
1. **Prove the exact cyclotomic identity:** `3^{2m} + 1 = prod_{d | m} Phi_{4d}(3)` for every odd `m = 2t+1` (since `4d` runs over all divisors of `4m` not dividing `2m`).
2. **Prove the non-primitive divisor rule and Zsigmondy lower bound:** For every odd `d | (2t+1)` with `d >= 1`, apply Zsigmondy's theorem to `3^{4d} - 1` (checking all exceptions: `n=2,6` — here `4d >= 4` and `4d != 6` so ZERO exceptions!) to prove that every odd `d | (2t+1)` contributes at least one **new, distinct** odd prime `q_d in Q_ram(N_t)` with `q_d == 1 (mod 4d)` (hence `q_d >= 4d + 1`). Note carefully `d = 5`: `Phi_{20}(3) = 5905 = 5 * 1181`, so `gcd(Phi_{4d}(3), 4d)` can be `5`, yet `Phi_{20}(3)/5 = 1181 > 1` is still primitive! State carefully whether `q_d` could fail to be distinct from `5` for any `d > 1` (hint: `ord_{q_d}(3) = 4d`, whereas `ord_5(3) = 4`!).
3. **Deduce `|Q_ram(2 * 3^{2t+1})| >= tau(2t+1)` unconditionally**, generalize to `2 * p^{2t+1}` (noting the exact exception check for Zsigmondy), and prove why `tau(2t+1) << (log N_t)^{o(1)}` is completely insufficient to cover the `N_t / 15 + O(1)` post-`{2,3,5}` survivors!
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 21 Agent 2:
**Optimal CRT Allocation Theorem: `Q_in` vs `Q_ram` vs `Q_out` Density-Per-Bit Inequality.**
For a positive even integer `N` and any odd prime `q >= 5`:
- Placing `q in Q_in` (`q | N`) imposes `1` residue condition on `N mod q`, costs `log q` in `log N`, and removes **2** residue classes of `k mod q` (`k == +/- 1`), giving survival factor `(q - 2) / q`.
- Placing `q in Q_ram` (`q | N^2 + 4`, only possible when `q == 1 (mod 4)`) imposes `N mod q in {+/- r_q}` (2 residue choices, still costs `log q` in `log N` via CRT!), and removes **1** residue class of `k mod q` (`k == N/2`), giving survival factor `(q - 1) / q`.
- Leaving `q in Q_out` costs `0` in `log N`, and removes `2` classes if `chi_D(q) = +1` (survival `(q - 2) / q`), or `0` if inert.
1. **Prove the exact local optimality inequality:** For every odd prime `q >= 5`, `(q - 2)/q < (q - 1)/q`, and compare the **exact** marginal log-survival per log-modulus `(log(1 - 2/q)) / log q` vs `(log(1 - 1/q)) / log q` (ratio -> `2` as `q -> inf`).
2. **Test the subtle mixed-CRT loophole:** Suppose we fix `N = M * P_r#` and choose `M` modulo `R = prod_{p_r < q <= B, q == 1 (4)} q` to force every `q | R` into `Q_ram(N)`. Prove whether the resulting survival ratio `|S(N)| * prod_{q | R} (1 - 1/q) * prod_{B < q <= N/2, split} (1 - 2/q)^{1/2}` is **strictly worse** or **strictly better** than just extending the primorial to `P_s#` of comparable size `N`! (Be careful about BOTH the `1/q` vs `2/q` saving AND the fact that `q | R` removes `q` from the `Q_out` split-prime product — exact comparison of `(1 - 1/q)` vs `(1 - 2/q)^{1/2}`!! WAIT: `(1 - 2/q)^{1/2} = 1 - 1/q - 1/(2q^2) - ... < 1 - 1/q`! Check this carefully!)
3. **State cleanly the resulting Optimal Covering Family Theorem (heuristic/proved clearly separated!)**: Can ANY choice of `Q_ram` CRT constraints beat `P_r#` asymptotically, and by what exact factor?
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous analytic number theory report for Project A109905 Wave 21 Agent 3:
**Exact Hypothesis Audit of BFI (1986) Theorem 10 (`4/7 - eps`) and Chen (1978) (`7.8342`) on the A109905 Pair-Elimination Congruence.**
Recall our `PD-1D-BV` route (which gives `liminf #{n <= X : a(n) > 0}/X >= 1/4 = 25.0%` unconditionally via Bombieri-Vinogradov level `1/2`):
For fixed `k_1 = P_r# * m_1 <= (log X)^2` and `k_2 = P_r# * m_2 <= (log X)^2`, we have the exact linear elimination identity:
`k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2)` where `p = P_n(k_1) <= X`.
So `d | P_n(k_2)` reduces to a congruence on primes `p == a (mod q)` with `a = -(k_2^{-1}) * (k_1 - k_2)(1 + k_1 k_2)` (after stripping `gcd(k_1, k_2)` and `gcd(d, k_1)`), where the modulus shift parameter is `|b| = |(k_1 - k_2)(1 + k_1 k_2)| <= (log X)^6`.
1. **State the exact hypotheses of Bombieri-Friedlander-Iwaniec (1986, Acta Math.) Theorem 10** (`Q = x^{4/7 - eps}` for primes `p == a (mod q)` averaged over **well-factorable** weights `lambda_q` of level `Q`): carefully verify (a) fixed nonzero integer `a` with `gcd(a, q) = 1`, (b) dependence of the implied constant `C(A, a, eps)` on `|a|` (is it polynomial in `|a|`, uniform for `|a| <= (log x)^6`, or only fixed `a`?), (c) well-factorability of the linear-sieve upper/lower-bound weights (Iwaniec 1980), (d) coprimality condition `gcd(k_2, d) = 1` and `gcd(b, q) = 1`.
2. **Audit Chen (1978) double-sieve (`8 -> 7.8342`, giving `25.53%`)**: does Chen's switching/Buchstab refinement require level `> 1/2`, or does it stay strictly inside Bombieri-Vinogradov `1/2 - eps`? What exact hypothesis must be verified for our varying shift `b = (k_1 - k_2)(1 + k_1 k_2)`?
3. **Give an honest verdict (`PROVED` / `CITATION_GAP` / `BLOCKED`)** on whether `25.53%` (Chen BV-only) and `28.57%` (BFI Thm 10) hold unconditionally with our exact pair-sieve parameters, and explicitly note whether improving `25% -> 28.57%` or `29.27%` bridges any part of the gap to `100%` (Outcome B).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp constructive/algebraic number theory report for Project A109905 Wave 21 Agent 4:
**Narrow Class Group, Fundamental Unit Norm, and Genus Theory in `K = Q(sqrt(N^2 + 4))`.**
Recall `4 P_N(k) = N^2 + 4 - (N - 2k)^2`, so with `omega_N = (N + sqrt(N^2 + 4))/2` (an algebraic integer satisfying `omega_N^2 - N omega_N - 1 = 0`, norm `N(omega_N) = -1`!):
`P_N(k) = -Norm_{K/Q}(k - omega_N)` for all `k in Z`!
1. **Fundamental unit check:** Since `N(omega_N) = -1` and `omega_N > 1` is in the order `O_N = Z[omega_N]` of discriminant `D_N = N^2 + 4`:
   - Prove rigorously that **`omega_N` IS the fundamental unit of the order `O_N = Z[omega_N]`** for ALL `N >= 1`! (Check: the smallest unit `eps = (u + v sqrt(D_N))/2 > 1` with `u, v >= 1` integers has `v >= 1`, hence `eps >= (sqrt(D_N - 4) + sqrt(D_N))/2 = (N + sqrt(N^2+4))/2 = omega_N`! Wait — check `N(eps) = +1` case `u^2 - v^2 D_N = 4` vs `N(eps) = -1` case `u^2 - v^2 D_N = -4`: for `v = 1`, `u = N` gives `-4`, and `u^2 - D_N = 4` has `u^2 = N^2 + 8`, impossible for `N >= 2` (`(N+1)^2 = N^2 + 2N + 1 > N^2 + 8` for `N >= 4`; check `N=1,2,3` explicitly!).)
   - What happens when `O_N` is NOT the maximal order `O_K` (i.e., `D_N = f^2 d_K` with `f > 1`, e.g., `N = 6 -> D = 40 = 4*10`, `f=2`!)? Can `omega_N` be a proper power of the fundamental unit of `O_K`? (Check `N=6`: `eps_10 = 3 + sqrt(10) = omega_6`! Check `N=1`: `D=5, omega_1 = phi`. Check `N=2`: `D=8, omega_2 = 1 + sqrt(2)`. Check `N=4`: `D=20 = 4*5, omega_4 = 2 + sqrt(5) = phi^3`! WHOA! `N = 4` has `omega_4 = phi^3`!!)
2. **Narrow class group & genus theory consequence:** Because `N(omega_N) = -1`, prove that in the **order `O_N`**, the narrow class group equals the ordinary class group (`Cl^+(O_N) = Cl(O_N)`), and compute the exact **2-rank `rk_2(Cl(O_N))`** in terms of `|Q_ram(N)|` (specifically `omega(D_N) - 1`, distinguishing odd `N` vs even `N`!).
3. **Consequence for `a(N) = 0`:** Explain rigorously what `a(N) = 0` asserts about the principal ideal class of `O_N` (no element `k - omega_N` with `1 <= k <= floor(N/2)` has prime norm) and prove whether genus theory / `h(D_N)` alone can force a prime in `1 <= k <= floor(N/2)` or produce a covering contradiction.
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp, exact Lean 4 formalization & adversarial audit report for Project A109905 Wave 21 Agent 5:
**Blueprint for Two High-Value Lean 4 Theorems (`brun_sieve_lower_bound_ratio` and `no_zero_with_card_S_lt_twelve`).**
Currently `ProofGen.A109905` has **169** audited theorems (zero `sorry`, zero `native_decide`, std axioms only, full-repo `lake build` exit 0, 19444 jobs).
1. **Unifying the Brun Sieve Analytic Chain in Lean 4:**
   We already have in `Covering.lean` and `PrimeExistence.lean`:
   - `brun_weighted_multi_block_error_le`
   - `interval_block_rem_abs_le`
   - `inv_one_sub_le_exp_two_mul` & `inv_prod_one_sub_le_exp_two_sum`
   - `brun_exp_ratio_at_quarter_lt_one` (`exp(1/2) * (e/8)^2 < 1`)
   - `brun_stirling_lower` (`(n : ℝ)^n ≤ Real.exp n * n.factorial`)
   - `tau_eq_two_pow_card_primeFactors_of_squarefree`
   Design the exact clean Lean 4 theorem statement and short proof strategy for a **single combined theorem** `brun_block_ratio_le_half`: given `b, c : ℕ` with `c = 2`, `δ = 1/4`, `n ≥ 1`, and a `Finset` of primes `q ≥ 5` with `∑ 1/q ≤ 1/4` (or block product bound `∏ (1 - 2/q)^{-1} ≤ exp(2 ∑ 2/q)`), prove the exact exponential-factor inequality `(∏_{i} (1 - 2/p_i)^{-1}) * (e * (∑ 2/p_i) / (2n))^{2n} ≤ ...` with zero `sorry` and zero `native_decide`! Point out any subtle missing bridge lemma (e.g., `((∑ w) ^ (2n)) / (2n)! ≤ (e * (∑ w) / (2n))^{2n}` from `brun_stirling_lower`!).
2. **Exact Audit of `survFactor n ≤ 23` (`12 ≤ |S(n)|`):**
   Using exact arithmetic, the set `{n > 0 : survFactor n ≤ 23}` has **72** elements (54 already Lean-verified for `≤ 15`, plus **18** new elements for `16 ≤ survFactor n ≤ 23`), and **`max n = 210` is STILL unchanged!**
   Verify the odd prime bound (`p - 2 ≤ 23 ==> p ≤ 23`, since `25` is composite!) and check the 18 new elements' `p`-adic limits (`v_2 ≤ 5` since `2^4 = 16 ≤ 23 < 32`, `v_3 ≤ 3` since `3^2 = 9 ≤ 23 < 27`, `v_5 ≤ 2` since `3*5 = 15 ≤ 23 < 75`, `v_7 ≤ 1` since `5*7 = 35 > 23`, `v_11..v_23 ≤ 1`).
   Verify that `24 ≤ survFactor n` implies `12 ≤ |S(n)|` for BOTH parities (`4 | n`: `24/2 = 12`; `4 ∤ n`: odd `≥ 25`, `(25-1)/2 = 12`!).
3. **Adversarial Check:** Flag any hidden hypothesis or proof pitfall in either theorem.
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
        f"A109905-W21-A{idx}",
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
        "wave": 21,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
