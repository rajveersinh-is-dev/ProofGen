"""Launch Wave 17: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_017"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, brutally honest analytic number theory report for Project A109905 Wave 17 Agent 1:
**Circle Method on `m^2 + 1 = p + j^2` (`a(2m) = 0`): Can `sum_{m <= X} |R_minor(m^2 + 1)|^2` Beat `X^3 / (log X)^2`?**
Observe the exact identity for even `N = 2m`:
  `P_{2m}(k) = k(2m - k) + 1 = (m^2 + 1) - (m - k)^2`  for `1 <= k <= m`, i.e., `j = m - k in [0, m - 1]`.
So `a(2m) = 0` iff `m^2 + 1` has NO representation `p + j^2` with `p` prime and `0 <= j <= m - 1`!
Write `R(n) = sum_{p + j^2 = n, p <= X^2+1, 0 <= j < X} (log p) = int_0^1 S_P(alpha) S_Q(alpha) e(-alpha n) d(alpha)`, where `S_P(alpha) = sum_{p <= X^2+1} (log p) e(alpha p)` and `S_Q(alpha) = sum_{0 <= j < X} e(alpha j^2)`.
1. **Main term size:** For typical `m <= X`, what is the Hardy–Littlewood main term `R_main(m^2 + 1)`? (`~ S(m^2+1) * m`! So `sum_{m <= X} |R_main(m^2+1)|^2 ~ c * X^3`, NOT `X^3 / (log X)^2` because of the `log p` weight!)
2. **Naive Bessel/Parseval barrier:**
   `sum_{m <= X} |R_minor(m^2 + 1)|^2 <= sum_{n <= X^2+1} |R_minor(n)|^2 <= int_m |S_P(alpha)|^2 |S_Q(alpha)|^2 d(alpha)`.
   Check the EXACT exponent! On minor arcs `q > Q`, Weyl/Gauss gives `|S_Q(alpha)| << X^{1+eps} / Q^{1/2}` (at best `X^{1/2+eps}` when `Q ~ X`!). And `int_0^1 |S_P(alpha)|^2 d(alpha) ~ X^2 log X`.
   So `sup_{alpha in m} |S_Q(alpha)|^2 * int |S_P(alpha)|^2 << X^{4+eps} / Q`, which at `Q ~ X` gives `X^{3+eps} log X` — **missing `X^3` by `Q` / `(log X)^C`!**
3. **Can you beat `X^3` using the ACTUAL sparse sum over `n = m^2 + 1` (instead of dropping to all `n <= X^2+1`)?**
   Analyze explicitly: `sum_{m <= X} |R_minor(m^2 + 1)|^2 = int_m int_m S_P(a) S_Q(a) conj(S_P(b) S_Q(b)) S_M(b - a) da db` where `S_M(g) = sum_{m <= X} e(g m^2)`.
   Does applying Holder / Bourgain / Miech (1968, Trans. AMS) / Brüdern–Perelli (`E(N) << N^{1-delta}` for `p + j^2 = n`) give ANY saving over `X^3` on the sparse sequence `n = m^2 + 1` (cardinality `X = sqrt(N)`)? Check exact exponents (`N^{1-delta}` vs `N^{1/2}`!).
4. Label every claim `PROVED`, `CANDIDATE`, `OPEN`, or `BLOCKED` honestly.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, exact literature & dependency audit for Project A109905 Wave 17 Agent 2:
**Effective Positive Density (`PD-Effective`): Exact Roadmap to Computable `X_0` Beyond `q_1' = 1`.**
Context already established:
- In ProofGen (Lean 4, std axioms only): `chi4_pair_pos`, `chi8_quad_pos`, `chi4_partial_sum_pos`, `chi8_partial_sum_pos` eliminate `q_1' = 1` (`q_1 in {1, 2, 4, 8}`); `effective_omission_cost_le_two` bounds the `p*`-omission density loss by factor `<= 2`.
- Classic Bombieri–Vinogradov is ineffective only because of a potential single exceptional real zero `beta_1` of a primitive real character `chi_1 (mod q_1)`.
- Modern literature provides explicit/effective variants isolating a single exceptional modulus `q_*` via **Deuring–Heilbronn repulsion** + **log-free zero-density estimates** (Gallagher 1970, Linnik, Pintz, Heath-Brown, Bombieri, Ram Murty, Ford, Thorner–Zaman).
Now construct a **minimal, gap-free logical blueprint** proving:
  `exists explicit X_0, c > 0 : forall X >= X_0, #{n <= X : a(n) > 0} >= c * X`!
1. Compare the two ways of handling an exceptional modulus `q_1 in (T, X^{1/2}]`:
   - **Omission route** (`k = 2m`, `p* nmid m`, `p* not in P(z)`): uses Lean-verified `effective_omission_cost_le_two`, yielding `c = 1/8 = 12.5%` (or `(1 - 1/p*)/4 >= 1/6`). What exact error estimate is needed on `q_1 nmid d` moduli?
   - **Discard route** (delete `q_1 | n`, cost `<= X / q_1 <= X / T`): preserves `c = 1/4 = 25.0%`. Wait — **CHECK:** in `PD-1D-BV`, we sieve `p = P_n(k_1) == 1 (mod k_1)` with `(a p + b)/c` prime; if `q_1` is excluded from `n`, does `q_1 | d` still appear in `a p + b == 0 (mod d)`? **YES! CHECK `q_1 | d` vs `q_1 | n`!!** (If `q_1 | d` is skipped in the sieve, you STILL lose the local factor at `q_1` — wait, `1 - 1/(q_1-1) >= 1 - 1/T = 1 - o(1)` if `q_1 > T`, whereas removing `q_1 | n` does NOT remove `q_1 | d`!)
2. **State the exact minimal effective BV hypothesis** required by `PD-Effective` (moduli `q <= Q` with `q_1 nmid q`, `q_1 > T`), and check whether standard **Gallagher (1970)** + **Landau–Page** + **Deuring–Heilbronn** supplies it with computable constants (marking unverified exact constants `CITATION_GAP`, never inventing theorem numbers!).
3. State whether the omission route (`12.5%`) or discard-`q_1`-from-`P(z)` route (`25.0% - o(1)` when `q_1 > T`!) is strictly simpler and cleaner!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, proof-driven mathematical report for Project A109905 Wave 17 Agent 3:
**Multiplicative–Additive Duality: `p - 1 = u v` with `u + v = N` and Odd/Even Structural Consequences.**
Notice the exact equivalence for ALL `N >= 1`:
  `a(N) > 0  <==>  exists prime p in [N, floor(N^2/4) + 1] and u, v >= 1 with u * v = p - 1 and u + v = N`!
(Since `P_N(k) = k(N-k)+1 = p iff p - 1 = k(N-k)` with `k + (N-k) = N`!)
1. **Prove the exact divisor-sum identity** over `N <= X` for `R(N) = #{k in [1, floor(N/2)] : P_N(k) prime}`:
   `sum_{N <= X} R(N) = sum_{p <= X^2/4 + 1} #{d | (p-1) : d <= (p-1)/d and d + (p-1)/d <= X}`!
   Wait: check the boundary `N = d + (p-1)/d`! For `p = u*v + 1` (`1 <= u <= v`), `u + v <= X` implies `u <= X/2` and `u*v <= X^2/4`, AND notice if `u = v`, then `N = 2u` and `k = u = N/2` gives `p = u^2 + 1` (Landau's problem!).
2. **Exact asymptotic of `sum_{N <= X} R(N)`:** By switching to `sum_{u <= X/2} sum_{u <= v <= X - u} 1_{uv + 1 prime}`, prove cleanly (via Brun–Titchmarsh or PNT in AP `pi(u(X-u)+1; u, 1)`) what the exact growth rate is: `sum_{N <= X} R(N) ~ c * X^2 / log X`! (Verify the exact constant `c` carefully using `int_0^{1/2} (1 - 2t) / (t * ...)` — careful about `u = 1` giving `v + 1 <= X`, `pi(X) ~ X / log X`, vs `u ~ X`!)
3. **Check whether the dual `p - 1 = u v` representation reveals ANY new unconditional obstruction to `a(N) = 0` or ANY new lower bound on `#{N <= X : a(N) > 0}`:**
   Specifically check: for a prime `p` with `p - 1 = 2^a * M`, `u + v = N` varies over all factorizations of `2^a * M`. Can a **large** `tau(p - 1)` concentration (e.g., primes with many divisors `p - 1` = smooth, cf. **Erdős 1935** / **Prachar 1955**) force a prime witness `p = k(N-k)+1` for a large set of `N`, OR is it blocked by the `u + v = N` constraint?
4. Label every claim `PROVED`, `CANDIDATE`, `BLOCKED`, or `OPEN`.
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, proof-driven report for Project A109905 Wave 17 Agent 4:
**Programme B — The `p + j^2 = m^2 + 1` Singular Series & Geometry of Known Even Zeros (`N = 6, 30, 54`).**
For even `N = 2m`, `a(2m) = 0` means `(m^2 + 1) - j^2` is composite for ALL `0 <= j <= m - 1`.
1. **Compute the exact local density / Hardy–Littlewood singular series** for `p + j^2 = m^2 + 1`:
   For every odd prime `q`, count the number of `j in Z/qZ` such that `q nmid (m^2 + 1 - j^2)`:
   - If `q | m^2 + 1`: `j^2 == 0 (mod q)` has **`1` forbidden class**, leaving `q - 1` good classes -> local factor `(q-1)/(q-1) = 1`? WAIT: check the ratio to random `1 - 1/q`! `(1 - 1/q) / (1 - 1/q) = 1`? NO! Since `p` is prime, `q nmid p`, so the ratio is **`((q - 1)/q) / ((q - 1)/q)` = `1`!** WAIT — check `1 - (1/q) / (1 - 1/q)`:
     - If `((m^2 + 1)/q) = +1`: `q` divides `m^2 + 1 - j^2` for **`2`** values of `j`, leaving `q - 2` classes! Ratio to `(1 - 1/q)` is **`(1 - 2/q) / (1 - 1/q) = (q - 2)/(q - 1) = 1 - 1/(q - 1)`**!
     - If `((m^2 + 1)/q) = -1`: `0` forbidden classes! Ratio to `(1 - 1/q)` is **`1 / (1 - 1/q) = q / (q - 1) = 1 + 1/(q - 1)`**!
     - If `q | m^2 + 1`: `1` forbidden class! Ratio is **`1`**!
   **Verify that exact formula!** `S(m^2 + 1) = prod_{q >= 3} (1 - ((m^2+1)/q) / (q - 1))` (with `q = 2` factor `2` if `m` even, `1` if `m` odd — check `m` odd: `m^2+1 == 2 (4)`, so `j` odd gives `m^2+1-j^2` odd, leaving `1/2` of `j`, which equals `(1 - 1/2)` so ratio = `1`; check `m` even: `m^2+1 == 1 (4)`, so `j` even gives `m^2+1-j^2` odd, leaving `1/2` of `j` — WAIT: `m` even makes `j=0` odd, `m` odd makes `j=0` even, so BOTH have `1/2` of `j` odd, giving `q=2` ratio `1`! Double-check `m=3: 10-j^2` for `j=0,1,2`: `10,9,6` — 1 odd out of 3; `m=2: 5-j^2` for `j=0,1`: `5,4` — 1 odd out of 2! So `q=2` ALWAYS leaves `1/2` of `j`, ratio = `1`!).
2. **OH! Notice the exact identity between `S(m^2+1)` and `P_{2m}(k)`'s `Q_in` primes!**
   When odd `p | m`, `m^2 + 1 == 1 (mod p)`, so **`((m^2+1)/p) = (1/p) = +1`**, giving factor **`1 - 1/(p-1) = (p-2)/(p-1)`** — which matches our EXACT Survivor Theorem `|S(2m)| / m ~ prod_{p|m} (1 - 2/p) / (1 - 1/p)`!!
   Compare the three known even zeros `m = 3, 15, 27` (`2m = 6, 30, 54`), listing `m^2 + 1`, its factorization, and the exact values of `m^2 + 1 - j^2` (`0 <= j <= m - 1`) that escape `Q_in`!
3. **Can `S(m^2 + 1)` be forced `<< 1 / (loglog m)^2`?** Note `prod_{q <= Y} (1 - ((m^2+1)/q)/(q-1))` is simply **`L(1, chi_{m^2+1})^{-1}`** (up to convergent factor)! Since `L(1, chi_D) << log D` (and `loglog D` under GRH), **`S(m^2 + 1) >> 1 / log m` unconditionally** (and `>> 1 / loglog m` under GRH)!
   **Verify that exact class-number link:** `S(m^2+1) = (constant) * (1 / L(1, chi_{4(m^2+1)}))` — wait: **`prod (1 - chi(q)/(q-1)) = (1 / L(1, chi)) * prod (1 - chi(q)/q) / ...`**, confirm the sign! (`L(1, chi)^{-1} = prod (1 - chi(q)/q)` — YES, **same** sign as `(1 - chi(q)/(q-1))`!).
   Hence `m^2 + 1` can have SMALL `S(m^2+1)` ONLY when `L(1, chi_{m^2+1})` is LARGE (maximal class number `h(D)` / regulator — matching our Wave 15–16 `ℚ(√(N²+4))` investigation!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `P_even_eq_sq_sub_sq`: for all `m k : ℕ` with `k ≤ m`, prove:
   `P (2 * m) k = m ^ 2 + 1 - (m - k) ^ 2`
   and `a_even_eq_zero_iff`: `a (2 * m) = 0 ↔ ∀ j ∈ Finset.range m, ¬ (m ^ 2 + 1 - j ^ 2).Prime` (for `m ≥ 1`, using the bijection `j = m - k` between `k ∈ [1, m]` and `j ∈ [0, m - 1]`).
2. `singular_series_factor_eq`: for any `p : ℚ` with `p ≠ 0` and `p ≠ 1`, prove:
   `(1 - 2 / p) / (1 - 1 / p) = 1 - 1 / (p - 1)`
   and for `p ≥ 3`, `1 - 2 / p ≤ 1 - 1 / (p - 1)` and `1 - 1 / (p - 1) = (p - 2) / (p - 1)`.
3. `a_pos_of_prime_witness`: for any `n k : ℕ` with `1 ≤ k`, `2 * k ≤ n`, and `(k * (n - k) + 1).Prime`, prove `0 < a n` (using `a_pos_iff`).
4. `a_pos_on_small_candidates`: write the clean tactic blueprint proving `a n ≠ 0` (i.e. `0 < a n`) for a list of explicit `(n, k)` witness pairs — e.g. `[(2,1),(3,1),(4,2),(5,2),(7,2),(8,2),(9,2),(10,2),(11,2),(12,2),(14,2),(15,2),(16,2),(18,2),(20,2),(21,2),(22,2),(24,2),(27,2),(33,2),(36,2),(42,2),(45,2),(48,2),(60,2),(66,2),(90,2)]` (check arithmetic for every pair — replace any composite witness with the true minimal `k`!) — and chaining with our verified `survFactor_le_nine_imp_le_ninety` to state:
   `∀ n, 0 < n → a n = 0 → n ∉ ({1, 6, 30, 54} : Finset ℕ) → 10 ≤ survFactor n`.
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
        f"A109905-W17-A{idx}",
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
        "wave": 17,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
