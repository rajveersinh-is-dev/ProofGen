"""Launch Wave 14: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_014"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, sharp Markdown proof for Project A109905 Wave 14 Agent 1:
**Exact Weighted Multi-Block Brun Error Bound (Connecting All Verified Lean 4 Pieces!).**
In ProofGen we have ALREADY **Lean-verified** (zero `sorry`, standard axioms only):
- `brun_multi_block_mobius_le`
- `brun_weighted_single_block_bounds` (`0 <= T_K(R) <= e_K(R)`)
- `brun_esym_le_pow_div_fact` (`K! * e_K(R) <= (sum_{q in R} p q)^K`)
- `brun_s0_bound_rational` (`s_0 <= 91/9 < 11`), `tau_eq_two_pow_card_primeFactors_of_squarefree`, `interval_block_rem_abs_le`.
Now write out with TOTAL precision the exact Lean-ready proof of the **single connecting theorem** `brun_weighted_multi_block_error_le`:
For pairwise disjoint finite sets `P : Fin J -> Finset alpha`, weights `p : alpha -> Q` with `0 <= p q <= 1`, `b >= 1`, `t j = 2*b - 1 + 2*j`, `T j = t j + 1 = 2*b + 2*j`, `X j = sum_{q in P j} p q`, `S j = sum_{i <= j} X i`, `V_gt j = prod_{i > j} prod_{q in P i} (1 - p q)`:
1. Prove the exact first-failure identity:
     `prod_{q in U} (1 - p q) - sum_{T subset U, chi^-(T)} (-1)^{|T|} w(T) = sum_{j : Fin J} V_gt j * sum_{A in goodLt j} (-1)^{|A| + K(A)} w(A) * T_K(P j)`
   and confirm the exact sign `(-1)^{|A| + K(A)} = (-1)^{2b + 2j} = +1`!
2. Using `0 <= T_K(P j) <= e_K(P j) <= X_j^{K(A)} / K(A)!` (already Lean-verified!), prove:
     `0 <= LHS <= sum_{j : Fin J} V_gt j * (sum_{A in goodLt j} w(A) * X_j^{T j - |A|} / (T j - |A|)!)`.
3. Using the Cauchy-product step `sum_{A in goodLt j} w(A) * X_j^{T j - |A|} / (T j - |A|)! <= sum_{m=0}^{T j} e_m(P_{<j}) * X_j^{T j - m} / (T j - m)! <= S_j^{T j} / T j!`, prove:
     `0 <= prod_{q in U} (1 - p q) - sum_{chi^-(T)} (-1)^{|T|} w(T) <= sum_{j : Fin J} V_gt j * (S_j^{T j} / T j!)`!
4. Note the exact subtlety: `e_m(P_{<j})` uses `A subset P_{<j}` with `|A| = m`, and `K(A) = T j - m` has `m <= t_{j-1} = T j - 2 <= T j`, so NO term is dropped incorrectly and every single inequality is exact!
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, honest literature/hypothesis audit report for Project A109905 Wave 14 Agent 2:
**Iwaniec's Well-Factorable Linear Sieve + BFI (1986) / Maynard (2020) Level `theta > 1/2` for A109905 Global Density `25.0% -> 28.57%`!**
Recall **Theorem PD-1D-BV** achieves `25.0%` (`1/4`, `2/theta` at `theta = 1/2`) unconditionally using standard BV on:
  `#{p <= k_1 X : p == 1 (mod k_1), (a p + b) / c prime}`
with `g = gcd(k_1, k_2)`, `a = k_2/g <= (log X)^2`, `c = k_1/g <= (log X)^2`, `b = (k_1 - k_2)(1 + k_1 k_2)/g` (`|b| <= (log X)^6`), `gcd(a, b) = 1`.
Now check with ruthless precision:
1. **Iwaniec (1980, Acta Arith. 36:171-202):** The upper-bound linear sieve (`kappa = 1`) admits **well-factorable** remainder weights `lambda_d` (`|lambda_d| <= 1`, supported on `d <= D`, such that for every `D_1, D_2 >= 1` with `D_1 D_2 = D`, `lambda` is a sum of `O_eps(1)` convolutions `alpha * beta` supported on `D_1, D_2`). With `z = D^{1/2}` (`s = 2`), the upper bound is `(2 + o(1)) V(z) e^gamma = (2/theta + o(1)) / log X`!
   - At `theta = 1/2` (BV): `2/theta = 4 -> 25.0%`.
   - At `theta = 4/7` (BFI 1986, Acta Math. 156:161-252): `2/theta = 7/2 = 3.5 -> 2/7 = 28.57%`!
2. **EXACT hypothesis audit of BFI (1986, Theorem 10 / Theorem 3) for `p <= k_1 X`, `p == 1 (mod k_1)`, `a p + b == 0 (mod d)`:**
   Notice we have **TWO** conditions on `p`: (i) `p == 1 (mod k_1)` (`k_1 <= (log X)^2`) and (ii) `a p + b == 0 (mod d)` (`d <= D`).
   Write `p == r_d (mod k_1 d)` by CRT (for `gcd(k_1, d) = 1`, `gcd(a b, d) = 1`): here **`r_d` depends on `d`**, NOT a fixed integer `a_0`!
   **DOES BFI (1986) allow `a_0 = r_d` varying with `d`, OR does BFI Theorem 1/10 strictly require a *fixed* integer `a_0`?**
   (Recall: in BFI 1986, the bilinear dispersion method works for `p == a_0 (mod q)` with `a_0` FIXED nonzero integer, `q <= x^{4/7 - eps}` — specifically for `p + 2 == 0 (mod d)`, `a_0 = -2` is FIXED! Here `a p + b == 0 (mod d)` gives `p == -b a^{-1} (mod d)`, which IS a fixed ratio `-b/a`, **compatible with BFI's Theorem 9/10 for rational shifts `a p + b`**, OR does it require Maynard 2020 / Bombieri-Friedlander-Iwaniec 1986 Theorem 10 for `a_1 p == a_2 (mod d)`?)
3. Check the EXACT status label (`PROVED` / `CANDIDATE` / `CITATION_GAP` / `REFUTED`) for `theta = 4/7 -> 28.57%`, and explain the clean difference from Wu's `29.27%`.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, self-contained Markdown report for Project A109905 Wave 14 Agent 3:
**Elementary Small-vs-Large Covering Tradeoff Inequality & Quantitative Necessity on `Q_out`.**
For ANY zero `N > 54` of A109905 with covering prime set `Q = Q_in cup Q_ram cup Q_out` (Lean-verified disjoint partition):
Let `S(N) = {k in [1, floor(N/2)] : forall p | N, p nmid P_N(k)}`.
Partition `Q_out` into:
- `Q_small = {q in Q_out : q <= N / 2}` (each hits at most `2 * ceil(N / (2q)) <= N/q + 2` elements of `[1, floor(N/2)]`),
- `Q_large = {q in Q_out : q > N / 2}` (each hits AT MOST `2` elements of `[1, floor(N/2)]`, Lean-verified `card_dvd_P_le_two_of_gt_half`!).
And recall `Q_ram` (each `q >= 5`, `|Q_ram| <= (2/log_2 5) log_2 N + o(1)`) hits at most `ceil(N / (2q)) <= N/(2q) + 1` elements (since `nu_q = 1` for ramified primes!).
1. Prove rigorously the exact **small-vs-large tradeoff inequality**:
     `|S(N)| <= sum_{q in Q_ram} (N/(2q) + 1) + sum_{q in Q_small} (N/q + 2) + 2 * |Q_large|`.
   Check every ceiling! (`q` kills `nu_q` residue classes mod `q` in an interval of length `floor(N/2)`, so at most `nu_q * (floor(N/2) / q + 1) <= nu_q * (N / (2q) + 1)` — **OH: exact for `nu_q = 1` AND `nu_q = 2`!!**)
2. Combine with `|S(N)| = (N_N - 1 + 1_{4|N})/2` and `|Q_ram| <= 0.862 log_2 N`:
   prove the sharp consequence on the **reciprocal weight + large-prime count**:
     `sum_{q in Q_small} (1/q + 2/N) + 2 |Q_large| / N >= |S(N)| / N - sum_{q in Q_ram} (1/(2q) + 1/N)`.
3. Check the two extreme regimes:
   - If `Q_large = empty` (`max Q <= N/2`), then `sum_{q in Q_small} 1/q >= |S(N)|/N - O(logloglog N)`. (Compare with `sum_{q <= N/2, chi_D(q)=1} 1/q ~ (1/2) loglog N`.)
   - If `Q_small = empty` (no small `Q_out` primes), then `|Q_large| >= (1/2) |S(N)| - O(N logloglog N)` — wait, check `sum_{q in Q_ram} 1/(2q) <= (1/2) sum_{q <= 0.862 log_2 N, q >= 5} 1/q = (1/2) logloglog N`!!
   OH! **Compare `(1/2) logloglog N` vs `|S(N)| / N >> 1 / (loglog N)^2`!**
   **WHOA — WAIT:** `logloglog N` is LARGER than `1/(loglog N)^2`! So `Q_ram` alone could have larger `sum 1/(2q)` than `|S(N)|/N` when `N` is primorial-like (`|S(N)|/N ~ 1/(loglog N)^2`), whereas when `N` is prime/semi-prime (`|S(N)|/N ~ 1/2`), `Q_ram` contributes only `o(1)`! Verify both cases honestly!
4. State clearly the exact Lean-formalizable form of Step 1. End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 14 Agent 4:
**Can `Q_ram` Alone Cover `S(N)` for Primorial `N = P_r#`? (Exact Quantitative Check!)**
Look at the astonishing discovery in Wave 14 Agent 3's prompt above:
For `N = P_r#`, `|S(N)| / N ~ c / (loglog N)^2`, while `|Q_ram| <= 0.862 log_2 N` primes `q >= 5` have MAX possible reciprocal sum
  `sum_{q in Q_ram} 1/(2q) <= (1/2) sum_{j=1}^{0.862 log_2 N} 1/p_{j+2} ~ (1/2) logloglog N >> 1/(loglog N)^2`!
WAIT A SECOND — **DOES `Q_ram` EVER COME CLOSE TO COVERING `S(N)`?!**
1. Recall `Theorem J2-Brun` (zero black box!) and `Theorem J2` (DHR):
   Since `Q_ram` is contained in the odd primes dividing `N^2 + 4`, we have `|Q_ram| <= 0.862 log_2 N`!
   By `Theorem J2`, **NO** set of `O(log N)` odd primes (even if ALL of them were `q >= 5` with `nu_q = 2`, let alone `nu_q = 1`!) can cover `[1, floor(N/2)]` — because `g_2(prod Q_ram; A) << (log N)^5 (loglog N)^8 << N`!
   **EVEN BETTER:** for `q in Q_ram`, `nu_q = 1` (dimension `kappa = 1`!!), so **Iwaniec's (1978) dimension-1 Jacobsthal bound `g(M) << r^2 (log r)^2`** gives:
     `g_1(prod Q_ram; N/2) << (log N)^2 (loglog N)^2`!!
2. **OH, WAIT!** On `S(N)`, `Q_in` ALREADY killed `2` and all `k == +-1 (mod p)` for `p | N`, leaving `S(N)` which is NOT an interval of consecutive integers — it's a `(1 - 2/p)`-sifted subset of `[1, floor(N/2)]`!
   Even on `S(N)`, can `Q_ram` (only `<= 0.862 log_2 N` primes, each killing `1` class mod `q`) cover ALL of `S(N)`?!
   Compute the CRT survivor fraction of `S(N)` after removing `Q_ram`:
     `prod_{q in Q_ram} (1 - 1/q) >= prod_{5 <= p <= C log N loglog N} (1 - 1/p) >> 1 / loglog N`!
   Multiplied by `|S(N)| >> N / (loglog N)^2`, the expected number of surviving `k` in `S(N)` not killed by `Q_in cup Q_ram` is:
     `>> N / (loglog N)^3 -> inf`!!
   **Verify that!** Even more rigorously, **by pure inclusion-exclusion / Brun on the combined modulus `M = prod(Q_in cup Q_ram)`**, `M` has at most `1.862 log_2 N` distinct primes!
   - Wait: `Q_in` gives `nu_p <= 2`, `Q_ram` gives `nu_q = 1`, so applying **`Theorem J2-Brun` to `Q_in cup Q_ram`** proves unconditionally (zero black box!) that `Q_in cup Q_ram` CANNOT cover `[1, floor(N/2)]` — there is an uncovered `k` in every window of length `K (1.862 log_2 N)^{11} (loglog N)^{14}`!
   - Thus there are **AT LEAST `Omega(N / ((log N)^{11} (loglog N)^{14}))` elements of `S(N)`** NOT killed by `Q_in cup Q_ram` — **ALL** of which must be killed by `Q_out`!!
   (And with DHR `J2`, at least `Omega(N / ((log N)^5 (loglog N)^8))` elements of `S(N)` survive `Q_in cup Q_ram`!!)
   **WHOA — THAT IS A BRAND-NEW, SUPER-SHARP, UNCONDITIONAL COROLLARY!!** Verify every single step!
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. chi4_pair_pos: for all `s : ℝ` with `0 < s` and all `k : ℕ`,
   `0 < ((4 * k + 1 : ℕ) : ℝ) ^ (-s) - ((4 * k + 3 : ℕ) : ℝ) ^ (-s)`.
2. chi8_quad_pos: for all `s : ℝ` with `0 < s` and all `k : ℕ`,
   `0 < (((8 * k + 1 : ℕ) : ℝ) ^ (-s) - ((8 * k + 3 : ℕ) : ℝ) ^ (-s)) - (((8 * k + 5 : ℕ) : ℝ) ^ (-s) - ((8 * k + 7 : ℕ) : ℝ) ^ (-s))`.
   (Hint: use strict convexity of `x ↦ x ^ (-s)` on `(0, ∞)` or `f(x) = x^(-s) - (x+2)^(-s)` has derivative `-s * (x^(-s-1) - (x+2)^(-s-1)) < 0`, via `StrictAntiOn` / `HasDerivAt`!)
3. card_dvd_P_le_interval_bound: for any `n q : ℕ` with `0 < q` and `q ∣ P n k` having at most `2` residue classes mod `q` (specifically `q` odd prime, `q ≤ n`, `q ∤ n ^ 2 + 4`), prove:
   `((Finset.Icc 1 (n / 2)).filter (fun k => q ∣ P n k)).card ≤ 2 * (n / (2 * q) + 1)`.
   (Or cleanly for any residue class `r mod q`: `((Finset.Icc 1 M).filter (fun k => k % q = r)).card ≤ M / q + 1`!)
4. union_bound_covering_tradeoff: given finite sets `S Q_ram Q_small Q_large : Finset ℕ` and `N : ℕ` such that
   `S ⊆ (Q_ram.biUnion (hit N)) ∪ (Q_small.biUnion (hit N)) ∪ (Q_large.biUnion (hit N))`,
   with `∀ q ∈ Q_ram, (hit N q).card ≤ N / (2 * q) + 1`,
   `∀ q ∈ Q_small, (hit N q).card ≤ 2 * (N / (2 * q) + 1)`,
   `∀ q ∈ Q_large, (hit N q).card ≤ 2`,
   prove:
   `S.card ≤ (∑ q ∈ Q_ram, (N / (2 * q) + 1)) + (∑ q ∈ Q_small, 2 * (N / (2 * q) + 1)) + 2 * Q_large.card`.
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
        f"A109905-W14-A{idx}",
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
        "wave": 14,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
