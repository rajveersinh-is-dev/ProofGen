"""Launch Wave 16: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_016"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, proof-driven Markdown report for Project A109905 Wave 16 Agent 1:
**Exact Ideal-Norm Counting & Small-Prime Obstruction in `K = Q(sqrt(N^2+4))`.**
We proved in Wave 15: `eps = (N + sqrt(N^2+4))/2` has `N(eps) = -1`, `Cl+(K) = Cl(K)`, `N(k - eps) = -P_N(k)`, and exact narrow class numbers for the known zeros: `h(5)=1 (N=1)`, `h(40)=2 (N=6)`, `h(904)=8 (N=30)`, `h(2920)=12 (N=54)`.
Also note our Wave 15 audit correction: for a prime element `pi = a_0 - b_0*eps`, `gcd(b_0, b_1) = gcd(a_0, b_0) = 1` always (NOT `> 1`).
Now prove rigorously:
1. **Trivial `|b_m| >= 2` forcing for `q < N`:** Since `P_N(k) = k(N-k)+1 >= N` for all `k in [1, N-1]`, NO principal split prime `q < N` can ever equal `P_N(k)`. Therefore every prime `q < N` dividing some `P_N(k)` (in particular ALL `q in Q_small = {q in Q_out : q <= N/2}`) satisfies `min_m |b_m| >= 2` automatically!
2. **Range `[N, N^2/4 + 1]` and the exact `a(N) = 0` criterion in `O_K`:** Prove cleanly that `a(N) = 0` iff NO prime ideal `q_frak` of norm `q in [N, N^2/4 + 1]` is principal with a generator `k - eps` for `k in [1, floor(N/2)]` (equivalently, every `q_frak` of norm `q in [N, N^2/4+1]` is either non-principal OR has `min_m |b_m| >= 2` OR has `|a_m| > floor(N/2)` when `|b_m| = 1` — wait: check the associate symmetry between `k` and `N - k`!).
3. **Count split primes vs principal `|b| = 1` elements in `[N, N^2/4 + 1]`:** For `a - b*eps` with `|b| = 1` and `|N(a - b*eps)| <= N^2/4 + 1`, show the exact count of lattice points with `|b| = 1` is `Theta(N)` (only `floor(N/2)` values up to symmetry!), whereas the number of ALL split prime ideals of norm `<= N^2/4 + 1` is `Theta(N^2 / log N)`, and the number of ALL algebraic integers (up to associates) of norm `<= N^2/4 + 1` in `O_K` is `Theta(N^2 / log N)` (Wait: regulator `R = log eps ~ log N`!).
   Compute the exact ratio `(count of |b|=1 norms) / (count of principal prime ideals of norm <= N^2/4+1)` and note how it relates to `h(D)` (`h(D) << N log N` by convexity / `N^{1+eps}` by Siegel). Label every claim `PROVED`, `CANDIDATE`, or `OPEN`.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, completely rigorous Markdown proof for Project A109905 Wave 16 Agent 2:
**The Higher-Moment No-Go Theorem: No Polynomial / Moment Bound Using `E[X], E[X^2], ..., E[X^m]` Can Beat Paley–Zygmund's `1/c_2 = 25.0%`!**
Recall our verified `Theorem PD-1D-BV` achieves global density `>= 1/4 = 25.0%` using `X_n = sum_{k = P_r# * m <= K} 1_{P_n(k) prime}` with `E[X] = lambda -> inf` and `E[X^2] <= c_2 lambda^2` (`c_2 = 4` from BV + 1D Selberg).
1. **Prove the exact Higher-Moment No-Go Theorem (PROVED):** For ANY `c_2 > 1` and ANY finite collection of finite moment upper bounds `E[Y^k] <= c_k` (`k = 3, ..., m`) consistent with `E[Y] = 1, E[Y^2] = c_2` (specifically `c_k >= c_2^{k-1}` for all `k >= 3`), the exact infimum of `P(Y > 0)` over all random variables `Y >= 0` satisfying `E[Y] = 1`, `E[Y^2] <= c_2`, `E[Y^k] <= c_k` (`3 <= k <= m`) equals **`1 / c_2` exactly**!
   **Proof idea to verify and make airtight:** Take a 2-atom (or 3-atom) distribution! Put mass `1/c_2 - eps` at `y_1 = c_2` and mass `eps` at `y_2`? WAIT — check if `c_k >= c_2^{k-1}` works directly with the **2-atom** distribution `P(Y = 0) = 1 - 1/c_2`, `P(Y = c_2) = 1/c_2`!!
   **CHECK THAT:** For `P(Y = c_2) = 1/c_2, P(Y = 0) = 1 - 1/c_2`:
   - `E[Y] = (1/c_2) * c_2 = 1`!
   - `E[Y^2] = (1/c_2) * c_2^2 = c_2`!
   - `E[Y^k] = (1/c_2) * c_2^k = c_2^{k-1}` for ALL `k >= 1`!
   - `P(Y > 0) = 1/c_2`!!
   **WHOA!!** What a **3-line, devastatingly clean proof!!** And for any sieve upper bounds `c_k` coming from `k`-dimensional Selberg sieve (`c_k >= c_2^{k-1}` — verify `c_3 = 32 >= 4^2 = 16`!), the extremal 2-atom law `{0, c_2}` is **100% feasible** for EVERY `m`, so NO combination of upper bounds on `E[Y^2], E[Y^3], ..., E[Y^m]` can EVER prove `P(Y > 0) > 1/c_2`!
2. **State the exact escape routes:** To beat `25.0%` for A109905, a proof MUST use at least one of:
   - (i) **Strict lower bound** on `E[Y^2]`? Wait: check if `E[Y^2] = c_2` with `c_3 < c_2^2` is impossible by Holder/Cauchy–Schwarz (`c_2^2 <= c_3`)!
   - (ii) **Lower** `c_2 < 4` (i.e., level of distribution `theta > 1/2` or Chen switching);
   - (iii) **Bounded support** `Y <= M` (`M < c_2`? No, `E[Y^2] = c_2` requires `M >= c_2`! Check what happens if `Y <= M` is combined with `E[Y^3] <= c_3`? No, `{0, c_2}` still fits whenever `M >= c_2`!);
   - (iv) **Non-moment / structural lower bounds** (e.g., Bonferroni on small `k`, switching sieve `w_{n,k}`, or `Y` conditioned on `n (mod q)`).
   Verify (i)–(iv) rigorously!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, exact analytic number theory report for Project A109905 Wave 16 Agent 3:
**Can Weighted/Switching Sieves or Truncation Beat `1/c_2 = 25.0%` Unconditionally Under Standard BV (`theta = 1/2`)?**
Wave 16 Agent 2 just noticed the **exact 2-atom extremal law** `P(Y = 0) = 1 - 1/c_2, P(Y = c_2) = 1/c_2` kills ALL higher-moment upper bounds `E[Y^k] <= c_k` whenever `c_k >= c_2^{k-1}`!
Now investigate **the remaining unconditional escape routes under standard BV (`theta = 1/2`)**:
1. **Exact 1D+Switching upper bound on `c_2` (Chen 1978 / Bombieri–Davenport 1966):**
   In the twin-prime / `ap + b` literature, `#{p <= x : (ap+b)/c prime} <= (C + o(1)) S(a,b,c) x / (log x)^2`:
   - Standard Selberg upper bound at `theta = 1/2` gives `C = 4` (`c_2 = 4 -> 25.0%`).
   - **Bombieri–Davenport (1966)** / **Pan (1978)** / **Chen (1978)**: can **Chen's switching / double-sieve** reduce the *upper* bound constant `C` below `4` using ONLY standard BV (`theta = 1/2`) — recall Chen (1978) proved `C <= 7.8342` for `2 C_2` (i.e. `C <= 3.9171`, giving `1/3.9171 = 25.53%`!)?
   Check **explicitly** whether Chen's `7.8342 C_2` applies to `#{p <= k_1 X : p == 1 (mod k_1), (a p + b)/c prime}` uniformly for `k_1, k_2 <= (log X)^2`! Identify the EXACT single lemma in Chen (1978) / Halberstam–Richert that must hold uniformly in `a, b, c, k_1`.
2. **Upper bound on `c_2` via `Y = X / lambda` with `P_n(k)` replaced by `P_n(k) * 1_{P_n(k) > X^{1-eps}}` (no effect) vs replacing primes by `P_2` (almost-primes):**
   Wait — `P_2` does NOT prove `a(n) > 0`! Only **exact primes** work for A109905.
   What about **weight modification** inside `X_n = sum_{k in S} w_k 1_{P_n(k) prime}`? Wave 11 A3 proved uniform weights beat all `w_k >= 0` for `k = P_r# * m`. What about **signed weights** `w_k in R` or **`n`-dependent weights `w(n)`** (e.g., **Maynard–Tao** weights `lambda_d` supported on `d | prod P_n(k)` — wait, Maynard–Tao gives `>= 1` prime in a tuple for a *positive proportion of `n`*, **NOT** necessarily `> 25%` — in fact Maynard–Tao's proportion is tiny, `exp(-O(k))`)!
3. **Label every route cleanly** (`PROVED` / `CANDIDATE` / `CITATION_GAP` / `REFUTED`) and state the **single sharpest unconditional density > 25.0%** attainable under standard BV (`theta = 1/2`).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, completely rigorous Markdown proof for Project A109905 Wave 16 Agent 4:
**Complete Classification of `|S(n)| <= 4` and Structural Anatomy of All Small-Survivor Candidates!**
Recall our exact verified survivor formula:
  `N_n = n * prod_{p | n} (1 - nu_p / p)`, where `nu_2 = 1` and `nu_p = 2` for odd `p | n`;
  `|S(n)| = (N_n - 1 + 1_{4|n}) / 2`.
We ALREADY verified deterministically for `n <= 20000`:
- `|S(n)| = 0`: `{1, 2, 3, 6}` (A109905 zeros: `{1, 6}`).
- `|S(n)| = 1`: `{4, 5, 9, 10, 12, 15, 18, 30}` (A109905 zero: `{30}`).
- `|S(n)| = 2`: `{7, 8, 14, 21, 24, 42}` (no zeros).
- `|S(n)| = 3`: `{20, 36, 60}` (no zeros).
- `|S(n)| = 4`: `{11, 16, 22, 27, 33, 45, 48, 54, 66, 90}` (A109905 zero: `{54}`).
1. **Prove UNCONDITIONALLY for ALL `n >= 1` (zero upper search bound!):**
   `N_n <= 9  ==>  p | n ==> p <= 11`, AND `v_2(n) <= 4`, `v_3(n) <= 3`, `v_5(n) <= 2`, `v_7(n) <= 1`, `v_{11}(n) <= 1`!
   **Proof:** Write `n = 2^{e_2} * prod_{p odd, p | n} p^{e_p}`. Then `N_n = (2^{e_2 - 1} if e_2 >= 1 else 1) * prod_{p odd} p^{e_p - 1} (p - 2)`!
   Each factor is a **positive integer**! Therefore `N_n <= 9` forces:
   - Every odd prime `p | n` satisfies `p - 2 <= 9`, so `p <= 11`!
   - If `e_2 >= 1`, `2^{e_2 - 1} <= 9`, so `e_2 <= 4`!
   - For odd `p | n`, `p^{e_p - 1} (p - 2) <= 9` gives: `p = 3 ==> e_3 <= 3`; `p = 5 ==> 3 * 5^{e_5 - 1} <= 9 ==> e_5 <= 2`; `p = 7 ==> 5 * 7^{e_7 - 1} <= 9 ==> e_7 <= 1`; `p = 11 ==> 9 * 11^{e_{11} - 1} <= 9 ==> e_{11} <= 1`!
   - Even better: check `5^2 = 25` gives `3 * 5 = 15 > 9`, so **`e_5 <= 1`!!** Check that!!
   - Check the exact product bound `n <= 2^4 * 3^3 * 5 * 7 * 11` — and even tighter, `|S(n)| <= 4 ==> N_n <= 9 ==> n <= 90`!
2. **Prove cleanly** that the complete set of `n >= 1` with `|S(n)| <= 4` is EXACTLY the 33 integers above, and verify directly why `30` and `54` are the ONLY zeros in `|S(n)| in [1, 4]` (e.g., list one prime witness `P_n(k)` for `n = 60, 66, 90`, etc. — carefully double-check arithmetic!).
3. **State the exact Lean 4 implication:** Every additional zero `N` of A109905 outside `{1, 6, 30, 54}` satisfies **`|S(N)| >= 5`** (equivalently `N_N >= 10`)!
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `quadNorm_eps_mul`: define `def quadNorm (N a b : ℤ) : ℤ := a ^ 2 - a * b * N - b ^ 2` and prove:
   - `quadNorm N a 1 = -(a * (N - a) + 1)`
   - `quadNorm N (-b) (b * N - a) = -quadNorm N a b`
   - `quadNorm N (b * N - a) (-(b * N - a) * N - b)`? (No, just the second step `b₂ = b * N + b₀`, i.e., for `a₁ = -b₀, b₁ = b₀ * N - a₀, a₂ = -b₁, b₂ = b₁ * N - a₁`, prove `b₂ = N * b₁ + b₀` and `Int.gcd b₀ b₁ = Int.gcd a₀ b₀`!)
2. `brun_stirling_lower`: for all `n : ℕ`, prove `(n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ)` (1–2 lines via `Real.pow_div_factorial_le_exp`!).
3. `moment_no_go_two_atom`: formalize the exact **Higher-Moment No-Go Theorem**! Given `c₂ : ℝ` with `1 ≤ c₂`, define `p := 1 / c₂`, and prove:
   - `p + (1 - p) = 1`
   - `0 ≤ p ∧ p ≤ 1`
   - `p * c₂ + (1 - p) * 0 = 1`
   - `p * c₂ ^ 2 + (1 - p) * 0 ^ 2 = c₂`
   - `∀ k : ℕ, 1 ≤ k → p * c₂ ^ k + (1 - p) * 0 ^ k = c₂ ^ (k - 1)`!
4. `N_surv_dvd_factor_bounds`: define the exact odd-prime factor `def survFactor (n : ℕ) : ℕ := (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)`.
   Prove that if `survFactor n ≤ 9`, then:
   - `∀ p ∈ n.primeFactors, p ≤ 11`
   - `n.factorization 2 ≤ 4`
   - `n.factorization 3 ≤ 3`
   - `n.factorization 5 ≤ 1`
   - `n.factorization 7 ≤ 1`
   - `n.factorization 11 ≤ 1`!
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
        f"A109905-W16-A{idx}",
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
        "wave": 16,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
