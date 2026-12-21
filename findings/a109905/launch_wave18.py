"""Launch Wave 18: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_018"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, sharp Markdown proof for Project A109905 Wave 18 Agent 1:
**Exact CRT Proof of `survFactor n = #{k in ZMod n : forall p | n, p nmid k(n-k)+1}` (Closing `5 <= |S(n)|` End-to-End!).**
Recall in ProofGen we have ALREADY **Lean-verified**:
- `no_zero_with_survFactor_le_nine`: `forall n > 0, a n = 0 -> n notin {1, 6, 30, 54} -> 10 <= survFactor n`
- `surv_half_card_eq`: `|S(n)| = (N_n - 1 + 1_{4 | n}) / 2` (exact symmetry relation!)
- `survFactor n := (if 2 | n then 2^(v_2(n) - 1) else 1) * prod_{p | n, p odd} p^(v_p(n) - 1) * (p - 2)`.
Now write out the **complete, gap-free proof** linking `survFactor n` to `N_n := #{k in ZMod n : forall p | n, p nmid k(n-k)+1}`:
1. **Prime-power count lemma:** Fix a prime `p | n` with `e = v_p(n) >= 1`. Show that for `k in ZMod (p^e)`, `p | k(n - k) + 1  <==>  (k mod p)^2 == 1 (mod p)` (since `p | n`).
   - For `p = 2`: `k^2 == 1 (mod 2) <==> k == 1 (mod 2)`, so the surviving `k in ZMod (2^e)` are the `2^{e-1}` **even** residues!
   - For odd `p >= 3`: `k^2 == 1 (mod p) <==> k == +-1 (mod p)` (two DISTINCT classes since `p >= 3`), so the surviving `k in ZMod (p^e)` are the `p^{e-1} * (p - 2)` residues not `== +-1 (mod p)`!
2. **CRT bijection:** Prove that `ZMod n ≃ ∏_{p | n} ZMod (p^{v_p(n)})` preserves the predicate `forall p | n, p nmid (1 - k^2)` exactly, hence `N_n = survFactor n` for ALL `n >= 1`!
3. **Final corollary:** Chain with `no_zero_with_survFactor_le_nine` and `surv_half_card_eq` to prove:
   - For ALL `n > 0`: `a n = 0 ∧ n ∉ {1, 6, 30, 54} → 10 ≤ N_n → 5 ≤ |S(n)|`!
   - Check the exact edge case `4 ∣ n` vs `4 ∤ n`: for `N_n = 10`, `(10 - 1 + 1)/2 = 5` (if `4 ∣ n`) and `(10 - 1)/2 = 4` (WAIT!! **CHECK `4 ∤ n` WITH `N_n = 10`!!** Can `N_n = 10` occur with `4 ∤ n`?! `10 = 2 * 5`, and `2 | survFactor n` requires `4 | n` since `2^{v_2 - 1}` is even iff `v_2 >= 2`, OR some odd `p | n` has `p - 2` even — wait `p - 2` is ODD for all odd `p`, and `p^{e-1}` is ODD! **SO `survFactor n` IS EVEN IFF `4 ∣ n`!!** Therefore `N_n = 10` implies `4 ∣ n`, giving `|S(n)| = (10 - 1 + 1)/2 = 5`, and if `4 ∤ n`, `N_n` is ODD so `N_n >= 11`, giving `|S(n)| = (11 - 1)/2 = 5`!! **BOOM — `5 ≤ |S(n)|` holds in BOTH cases!!**)
Verify every detail! End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest analytic number theory audit for Project A109905 Wave 18 Agent 2:
**Correction of W17 A1's Major-Arc Cutoff (`Q = (log X)^B`, NOT `Q = X`) & Non-`L^2` Alternatives for `m^2 + 1 = p + j^2`.**
In Wave 17 Agent 1, we set `Q ~ X` inside `int_m |S_P(a)|^2 |S_Q(a)|^2 da << X^4 log X / Q`, claiming the gap to `X^3` was only `log X`!
1. **Audit that error sharply:** If `Q ~ X`, then the *major* arcs `q <= Q` include ALL moduli `q <= X`, where evaluating `S_P(a/q + beta)` requires GRH / Siegel–Walfisz far beyond unconditional reach (`q <= (log X)^B`)!
   With the true **unconditional** major-arc cutoff `Q = (log X)^B`:
   - `sup_{a in m} |S_Q(a)| << X (log X)^{-B/2}` (from Gauss/Weyl),
   - `int_m |S_P|^2 |S_Q|^2 << X^4 / (log X)^{B - 1}`!
   So Bessel over all `n <= X^2` misses the `X^3` main-term energy by a **FULL POWER `X / (log X)^{B - 1}`**, NOT `log X`!
   (Check also whether Bombieri–Vinogradov allows major arcs up to `Q = X^{1/2}`: NO, you can't handle `a/q` with `q <= X^{1/2}` in a **pointwise** minor/major split without `q <= X^{1/2}` being on *average* over `n`, which still leaves `Q = X^{1/2}` giving `X^4 / X^{1/2} = X^{3.5} >> X^3`!)
2. **Check non-`L^2` circle-method / sieve alternatives for `a(2m) > 0` (`m^2 + 1 = p + j^2`):**
   Specifically, can **ANY** unconditional method (weighted/switching sieve, Harman's sieve, `L^1` circle method, or **Iwanec's half-dimensional sieve** for `p = m^2 + 1 - j^2` as `m` varies over `[1, X]`) prove `liminf_{X->inf} #{m <= X : a(2m) > 0} / X > 1/4 = 25.0%`?
   Check whether fixing `j` and running BV on `m^2 + 1 - j^2` fails (degree-2 polynomial in `m`!) vs switching variables (`m - j = k`).
3. Label every result `PROVED`, `CANDIDATE`, `BLOCKED`, or `OPEN`.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, proof-driven analytic number theory report for Project A109905 Wave 18 Agent 3:
**Parameter-Range Optimization of `Theorem PD-1D-BV`: Can Growing `K = X^delta` or `K = exp(c sqrt(log X))` Change `25.0%`?**
Recall `Theorem PD-1D-BV` takes `k = P_r# * m <= K` with `K = floor((log X)^2)`, uses `k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2)` with `p = P_n(k_1) <= k_1 X`, runs 1D Selberg + Bombieri–Vinogradov (`theta = 1/2`, `d <= D`), and gets `liminf_{X->inf} #{n <= X : a(n) > 0} / X >= 1/4 = 25.0%`.
Now test **systematically** whether ANY choice of `K = K(X)` (e.g., `K = (log X)^A`, `K = exp(c sqrt(log X))`, `K = X^delta` for `delta in (0, 1/2)`) changes the lower density `1/4`!
1. **Effective BV level as a function of `K = X^delta`:**
   `p = P_n(k_1) = k_1(n - k_1) + 1` has size `~ k_1 X = X^{1 + delta}` (for `k_1 ~ K`).
   Wait — **STOP AND CHECK THE MODULUS `k_1 d`!!**
   In BV for `#{p <= k_1 X : p == 1 (mod k_1), a p + b == 0 (mod d)}`:
   The combined modulus is `q = k_1 d`! Standard BV holds for `q <= (k_1 X)^{1/2} / (log X)^B`!
   Therefore:
   `d <= (k_1 X)^{1/2} / (k_1 (log X)^B) = X^{1/2} / (k_1^{1/2} (log X)^B) = X^{(1 - delta)/2} / (log X)^B`!!
   **CHECK THAT:** At `z = D^{1/2}`, `log z = ((1 - delta)/4) log X`, so `2 / (log z / log X) = 4 / (1 - delta)`? WAIT: `log p = (1 + delta) log X`, so **`p` contributes `(1 + delta) log X` in `pi(k_1 X; k_1, 1) ~ k_1 X / (phi(k_1) (1 + delta) log X)`**!
   Compute the **exact** ratio `E[X^2] / E[X]^2`:
   - `E[X]` has `1 / ((1 + delta) log X)` (WAIT: for fixed `n <= X`, `P_n(k) ~ k X` has `log P_n(k) = (1 + delta) log X`!)
   - `E[X^2]` has `2 / (log z * log(k_1 X))`!
   - Thus **`c_2(delta) = (2 / (log z / log X)) * (1 + delta) = (4 / (1 - delta)) * (1 + delta)`**? Wait — check the exact factor of `2`: at `delta = 0`, `c_2(0) = 4` (`25.0%`); for `delta > 0`, `(1 + delta) / (1 - delta) > 1`, so `c_2(delta) = 4 (1 + delta) / (1 - delta) > 4`!!
2. **Double-check sub-polynomial `K = exp(c sqrt(log X))`** (so `delta -> 0`) and **non-uniform `k_1` near `X^{delta_1}`, `k_2` near `X^{delta_2}`** (`delta_1 + delta_2 > 0`).
3. **State cleanly the exact optimization theorem:** `delta = 0` (`K` sub-polynomial, e.g., `(log X)^2`) is the unique global optimum of `c_2(delta) = 4(1+delta)/(1-delta)` (WAIT: check the `(k_1, k_2)` cross-term in `p = P_n(k_1)` for `k_1 << k_2` — does choosing `k_1` SMALL and `k_2` LARGE help, or does `a = k_2/g` inside `d` still give `c_2 >= 4`?!).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, unified synthesis report for Project A109905 Wave 18 Agent 4:
**Anatomy of a Hypothetical Fifth Zero `N`: Unified Necessary-Conditions Theorem & Quantitative Cross-Check at `N = 10^9`.**
Combine ALL verified/proved necessary conditions for ANY zero `N` of A109905 outside `{1, 6, 30, 54}`:
1. `N > 10^9` (OEIS computational bound; explicitly labelled `CITED_COMPUTATIONAL`, not Lean-verified).
2. `survFactor N >= 10` (`N_N >= 10`, **`|S(N)| >= 5`**; Lean-verified `no_zero_with_survFactor_le_nine` + W18 A1 parity).
3. `Q = Q_in cup Q_ram cup Q_out` disjoint partition (Lean-verified `Q_disjoint_partition`).
4. `2^{|Q_in|} * 5^{|Q_ram|} <= N(N^2 + 4)` (Lean-verified `horn_one_bis_combined_bound`), so `|Q_in| + |Q_ram| <= (1 + 2/log_2 5) log_2 N + o(1) ~ 1.8614 log_2 N`.
5. `Q_out subset {q prime : q >= 7}` (Lean-verified `Q_out_prime_ge_seven`).
6. `g_2(M; A) <= K r^{11} (log r)^{14}` (`Theorem J2-Brun`, zero black box) and `<= K r^5 (log r)^8` (DHR `Theorem J2`).
7. `|S(N) \ covered(Q_in cup Q_ram)| >= Omega(N / ((log N)^{11} (loglog N)^{14}))` (all killed by `Q_out`).
8. CRT prescription limit `Y <= (1 + o(1)) log N`, leaving `>= c N / (loglog N)^2` survivors.
9. In `K = Q(sqrt(N^2 + 4))`: `min_m |b_m| >= 2` for every principal prime ideal of norm `q < N`.
Now compute rigorously at `N = 10^9` (exact `log_2(10^9) = 29.89735`, `ln(10^9) = 20.72327`, `ln ln(10^9) = 3.03126`):
- Upper bound on `|Q_in| + |Q_ram|` from Horn I-bis: `floor(1.8614 * 29.89735 + 2/log_2 5) = ?` (check `2^{|Q_in|} * 5^{|Q_ram|} <= 10^{27} + 4*10^9` directly: `log_2(10^9) + log_5(10^{18}) = 29.897 + 25.753 = 55.65`, so **`|Q_in| + |Q_ram| <= 55`!** — wait: check `|Q_in| <= 29` and `|Q_ram| <= 25` separately, since `p_r <= N` uses `P_r# <= N`, giving `|Q_in| <= 9` primes `2*3*5*7*11*13*17*19*23 = 223,092,870 <= 10^9` (`p_10 = 29` gives `6.47*10^9 > 10^9`)!! **OH, HUGE DIFFERENCE: `|Q_in| <= 9` (NOT `29`!)** because `Q_in` primes multiply together to divide `N`, NOT just `2^{|Q_in|} <= N`!!).
- **Check that exact primorial tightening of Horn I-bis!** Since `prod_{p in Q_in} p <= N` AND `prod_{q in Q_ram} q <= N^2 + 4`, we actually have `|Q_in| <= (1 + o(1)) log N / loglog N` and `|Q_ram| <= (2 + o(1)) log N / loglog N`, so **`|Q_in| + |Q_ram| <= (3 + o(1)) log N / loglog N` = `o(log N)`!!**
  **WHOA — verify that at `N = 10^9`:** `prod_{q <= 53, q == 1 (4)} q` vs `10^{18}` (`5*13*17*29*37*41*53*61*73 = 1.15 * 10^{13}`, adding `89*97` gives `10^{17}`, adding `101` exceeds `10^{18}` — so **`|Q_ram| <= 11`**, hence **`|Q_in| + |Q_ram| <= 20`**, NOT `55`!!).
- Check whether this tighter `o(log N)` bound improves `J2-Brun` / `J2` on `Q_in cup Q_ram`: `W = K (log N / loglog N)^{11} (loglog N)^{14} = K (log N)^{11} (loglog N)^3` (saving **`(loglog N)^{11}`** in `Q_in cup Q_ram` survivors!!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `surv_even_iff_four_dvd`: for all `n : ℕ` (`0 < n`), prove:
   `Even (survFactor n) ↔ 4 ∣ n`.
   (Every odd prime `p ≥ 3` has `p^(e-1) * (p - 2)` odd, so `survFactor n` is even iff `2 ∣ n` and `n.factorization 2 ≥ 2`, iff `4 ∣ n`!)
2. `a_zero_imp_card_surv_ge_five_of_eq`: given `survFactor n = N_n` (and using our verified `no_zero_with_survFactor_le_nine` + `surv_half_card_eq` + `surv_even_iff_four_dvd`), prove:
   `0 < n → a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 5 ≤ (N_n - 1 + if 4 ∣ n then 1 else 0) / 2`.
   (Check both `4 ∣ n` (`N_n ≥ 10 ⇒ (N_n)/2 ≥ 5`) and `4 ∤ n` (`N_n` odd and `≥ 10 ⇒ N_n ≥ 11 ⇒ (N_n - 1)/2 ≥ 5`)!)
3. `primorial_horn_one_bis`: strengthen our verified `horn_one_bis_combined_bound` using `∏_{p ∈ Q_in} p ≤ N` and `∏_{q ∈ Q_ram} q ≤ N ^ 2 + 4` (for `Q_in ⊆ N.primeFactors` and `Q_ram ⊆ (N ^ 2 + 4).primeFactors`):
   prove `(∏ p ∈ Q_in, p) * (∏ q ∈ Q_ram, q) ≤ N * (N ^ 2 + 4)` (1-liner via `Nat.prod_primeFactors_dvd` / `Finset.prod_dvd_prod`!).
4. `even_n_two_adic_count`: for any odd `m : ℕ` (`m ≥ 1`), prove:
   `((Finset.range m).filter (fun j => Odd (m ^ 2 + 1 - j ^ 2))).card = (m - 1) / 2`.
   (Since `m` is odd, `m^2 + 1` is even, so `m^2 + 1 - j^2` is odd iff `j` is odd; count odd `j < m` via the bijection `t ↦ 2 * t + 1` from `Finset.range ((m - 1) / 2)` — wait, check `m = 3`: odd `j < 3` is `{1}`, count `1 = (3 - 1)/2`; `m = 5`: `{1, 3}`, count `2 = (5 - 1)/2`! Exact!)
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
        f"A109905-W18-A{idx}",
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
        "wave": 18,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
