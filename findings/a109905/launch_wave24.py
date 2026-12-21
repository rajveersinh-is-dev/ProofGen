"""Launch Wave 24: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_024"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous proof-driven report for Project A109905 Wave 24 Agent 1:
**Ensuring `P_r` Almost-Primes Lie Inside the Survivor Set `S(N)` (`gcd(P_N(k), N) = 1`).**
In Wave 23, Agent 3 proved (pending exact `f_2, F_2` verification) a uniform-in-`N`, zero-character-sum `κ = 2` Richert weighted sieve theorem: for all `N >= N_0`, there exists `k in [1, floor(N/2)]` with `(P_N(k), P(z)) = 1` (`z = N^{(1-eps)/s}`) and `Ω(P_N(k)) <= 7`.
1. **Check the subtle `gcd(P_N(k), N) = 1` gap:**
   Could the `P_7` value `P_N(k)` produced by the sieve be divisible by a prime `p | N` with `p >= z`?
   Prove cleanly that the total number of `k in [1, floor(N/2)]` with `(P_N(k), N) > 1` AND `(P_N(k), P(z)) = 1` is AT MOST:
   `sum_{p | N, p >= z} #{k in [1, floor(N/2)] : p | P_N(k)} <= sum_{p | N, p >= z} (2 * (N/2) / p + 2)`.
   Bound the number of primes `p | N` with `p >= z` by `log N / log z = s / (1 - eps) = O(1)`!!
   (Check: `z^{#{p|N, p>=z}} <= prod_{p|N, p>=z} p <= N`!)
   Deduce the **exact uniform bound**:
   `#{k <= N/2 : (P_N(k), P(z)) = 1 and (P_N(k), N) > 1} <= (log N / log z) * (N / z + 2) << N^{1 - (1-eps)/s} = o(N / (log N)^2)`!
2. **Consequence:** Because the Richert weighted main term is `>> N / (log N)^2`, subtracting those `O(N^{1 - 1/(2s)})` non-survivors leaves the weighted sum STRICTLY positive — proving that for all `N >= N_0`, there exists **`k in S(N)`** (automatically coprime to `N`, all prime factors in `Q_ram(N) union Q_out(N)`!) with `Ω(P_N(k)) <= r`!
3. **Note the exact parity edge case for odd `N`:** `N` odd allows `p = 2` to divide `P_N(k)` only if `2 < z` (already sifted out by `P(z)`!). Verify `k in S(N)` works identically for even and odd `N`.
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a **zero-black-box** Programme A/B sieve report for Project A109905 Wave 24 Agent 2:
**Eliminating Cited `f_2, F_2` Tables: Self-Contained Uniform-in-`N` `P_r(P_N(k))` via Our Brun Combinatorial Sieve (`κ = 2`).**
In Wave 23 Agent 3, the uniform-in-`N` `P_7` theorem used two cited DHR table values (`f_2(16) >= 0.82`, `F_2(8) <= 1.22`).
Earlier in Waves 8–21, we established (with Lean-verified core inequalities `brun_weighted_multi_block_error_le`, `inv_prod_one_sub_le_exp_two_sum`, `brun_block_error_envelope`, `brun_block_ratio_lt_one_at_quarter`) a **100% self-contained, zero-black-box** Brun combinatorial sieve for `κ = 2`!
1. **Compute the exact zero-black-box sifting limit `s_0` of our Brun combinatorial sieve (`(b, δ) = (2, 0.25)`):**
   Recall Wave 15 gave `s_0 <= 11` (unweighted `z = D^{1/11}`). Without ANY weights, `z = N^{(1-eps)/11}` and `M = N^2/4` give `Omega(P_N(k)) <= floor(22 / (1-eps)) = 22` (`P_{22}` completely black-box-free!).
2. **Apply Richert weights with `z = D^{1/s}`, `y = D^{1/2}` using ONLY our self-contained Brun `f_2^{Brun}(s) = 1 - E(s)` and `F_2^{Brun}(u) = 1 + E(u)`!**
   Recall Wave 15's exact bound: for `c = 2, δ = 1/4`, the geometric ratio is `rho = exp(1/2) * (e/8)^2 < 0.1904` (or `exp(2*0.25)*(e*0.25/2)^2` — verify exact `b`-dependent first term `(e*δ / (2b))^{2b}`!).
   Choose an explicit `s` (e.g., `s = 16`, `s = 20`, or `s = 24`) where the **explicit closed-form** Brun error `E(s/2)` is proved `< 0.20` (and `E(s) < 0.05`!) with ZERO numerical table lookup!
   Compute the resulting **100% zero-black-box, uniform-in-`N` `P_r`** (`P_7`? `P_8`? `P_9`? `P_{10}`?) line-by-line!
3. **Compare honestly:** `P_r` (zero black box) vs `P_7` (W23 A3 cited DHR `f_2, F_2`) vs fixed-`N` `P_2` (Iwaniec 1978).
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp analytic sieve report for Project A109905 Wave 24 Agent 3:
**Can Uniform-in-`N` `P_7` (from `κ = 2` Richert Weights) Be Pushed to `P_6` or `P_5`?**
In Wave 23 Agent 3, `κ = 2`, `D = N^{0.99}`, `M = N^2/4`, Richert weights with `s = 16, α = 1/2, λ = 3.8` gave `Ω(P_N(k)) < 3.8 + 4.0404 = 7.8404`, hence uniform **`P_7`** (using cited `f_2(16) >= 0.82, F_2(8) <= 1.22`).
1. **Optimize `(s, α, λ)` in Richert's simple logarithmic weight `w(k) = 1 - (1/λ) sum_{z <= p < y} (1 - log p / log y)`:**
   Specifically test `y = D^α` with `α ∈ {0.5, 0.6, 0.65, 0.7, 0.75}` and `s ∈ {10, 12, 14, 16, 20}`!
   Recall the EXACT integral:
   `I_bare(s, α) = int_{1/s}^{α} (1 - t/α) (2/t) dt = 2 (log(s*α) - 1 + 1/(s*α))`.
   And the exact `Ω` bound is `λ + 2 / (α * (1 - eps))`.
   For `P_6`, we need `λ + 2/α < 7` (e.g., at `α = 0.65`, `2/α = 3.077`, leaving budget `λ < 3.92`; check `s = 10` where `s*α = 6.5`, `I_bare = 2*(ln 6.5 - 1 + 1/6.5) = 2.051`!).
   For `P_5`, we need `λ + 2/α < 6` (e.g., at `α = 0.75`, `2/α = 2.667`, leaving `λ < 3.33`; check `s*α` and `s' = s(1-α)` vs `α_2 ≈ 4.3`!).
2. **Test Greaves / Halberstam–Richert weighted sieve (Ch. 10) for `κ = 2`:**
   What gain does adding a second cutoff / upper weight (dropping primes `p >= z_2` or using `1 - (1/λ) sum (1 - log p / log y)`) give for `κ = 2, u = 2`? Remember in `α = 0.75`, `s' = s(1-0.75) = s/4` — at `s = 20`, `s' = 5 > β_2 ≈ 4.2665`, so `F_2(s')` is finite and bounded!
3. **Strict honesty audit:** Explicitly separate (i) exact analytic algebra (`I_bare`, `2/α`, `s'`), (ii) cited DHR `f_2(s), F_2(u)` values (flag every single cited value as `CITATION_GAP`!), and (iii) exact smallest `r` justified. Never fabricate a table value!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp structural/algebraic Programme B report for Project A109905 Wave 24 Agent 4:
**Universal Prime-Forcing Families & Pushing the Purely Theoretical Lower Bound Beyond `N >= 29`.**
We verified in Lean 4:
- `no_zero_with_card_S_lt_twelve`: `∀ N > 0, a N = 0 → N ∉ {1, 6, 30, 54} → 24 ≤ survFactor N ∧ 12 ≤ |S(N)|`.
- In Wave 23, pure `24 ≤ survFactor N` alone gave `N >= 29` (and `N >= 58` for even `N`).
1. **Immediate prime-killing lemma:** For EVERY prime `N >= 2`, `k = 1` lies in `[1, floor(N/2)]` (wait: check `N = 2`: `floor(2/2) = 1`; `N >= 3`: `1 <= floor(N/2)`!) and `P_N(1) = 1 * (N - 1) + 1 = N`, which is prime! Hence **`a(N) >= N > 0` for every prime `N`!** That immediately kills `N = 29, 31, 37, 41, ...`!
2. **Test other universal small-`k` prime-forcing rules:**
   - `k = 2`: `P_N(2) = 2N - 3` (for `N >= 4`).
   - `k = 3`: `P_N(3) = 3N - 8` (for `N >= 6`).
   - `k = 4`: `P_N(4) = 4N - 15` (for `N >= 8`).
   - For `N = 2*p` (`p` odd prime): `survFactor(2p) = p - 2`, so `survFactor(2p) >= 24 ==> p >= 26 ==> p >= 29 ==> N >= 58`.
   - For `N = 2^a`: `survFactor(2^a) = 2^{a-1} >= 24 ==> a >= 5` (`N = 32 -> sf = 16 < 24`, **`a >= 6 ==> N >= 64`!**).
   - For `N` odd with `N >= 29`: check **`30` (known zero), `31` (prime), `32` (`sf=16`), `33` (`sf=9`), `34` (`sf=15`), `35` (`sf=15`), `36` (`sf=6`), `37` (prime), `38` (`sf=17`), `39` (`sf=11`), `40` (`sf=12`), `41` (prime), ...** — wait: what is the **smallest non-prime `N`** with `survFactor(N) >= 24`?! (Check `N = 33, 35, 39, 45, 49`! `49 = 7^2 -> sf = 7*5 = 35 >= 24`, `39 = 3*13 -> sf = 11`, `45 = 9*5 -> sf = 9`, `51 = 3*17 -> sf = 15`, `55 = 5*11 -> sf = 27 >= 24`! So **`N = 49`** is the smallest non-prime with `sf >= 24` — AND `P_49(2) = 95` composite, `P_49(4) = 181` prime!)
3. **Explain the honest structural ceiling:** What general theorem (without listing `n` one by one) pushes the pure-theory lower bound on an additional zero past `N >= 29`? Clearly distinguish general theorems from finite-list case elimination!
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a crisp Lean 4 formalization & adversarial audit report for Project A109905 Wave 24 Agent 5:
**Blueprints for Three Clean Lean 4 Theorems (`a_pos_of_prime`, `richert_omega_bound_real`, `card_non_survivor_dvd_ge_z_le`).**
Currently `ProofGen.A109905` has **181** audited theorems (zero `sorry`, zero `native_decide`, zero long-line warnings, std axioms only).
1. **`a_pos_of_prime`**: `∀ {N : ℕ}, N.Prime → 0 < a N`.
   Check `N = 2` (`2 / 2 = 1`, `k = 1`, `P 2 1 = 2` prime!), `N ≥ 3` (`1 ≤ N / 2`, `k = 1`, `P N 1 = N` prime!). Give a 4-line zero-`sorry` Lean 4 proof using `a_pos_iff`. Also state corollary `no_zero_of_prime : ∀ {N : ℕ}, N.Prime → a N ≠ 0`.
2. **`richert_omega_bound_real`**: pure real-algebra heart of the Wave 23/24 uniform-in-`N` `P_r` theorem!
   Given any `L : List ℕ` (prime factorization of `v = P_N(k)` with multiplicity, `v = L.prod`, all `p ∈ L` satisfy `z ≤ (p : ℝ)`), `y M λ : ℝ` with `1 < y`, `0 < v`, `(v : ℝ) ≤ M`, and:
   `((L.filter (fun p => (p : ℝ) < y)).map (fun p => 1 - Real.log (p : ℝ) / Real.log y)).sum < λ`,
   prove: `(L.length : ℝ) < λ + Real.log M / Real.log y`!
   (Proof outline: split `L` into `< y` and `≥ y`; for `p ≥ y`, `1 - log p / log y ≤ 0`; sum over ALL `p ∈ L` gives `L.length - (∑ log p) / log y = L.length - log (L.prod) / log y ≥ L.length - log M / log y`!)
3. **`card_non_survivor_dvd_ge_z_le`**: formalizing Wave 24 Agent 1's `S(N)` cleanup!
   For any `N z : ℕ` (`1 ≤ N`, `2 ≤ z`), let `Q := N.primeFactors.filter (fun p => z ≤ p)`.
   Prove: `z ^ Q.card ≤ N` (since `∏_{p ∈ Q} p ∣ N` and each `p ≥ z`!) AND
   `((Finset.Icc 1 (N / 2)).filter (fun k => ∃ p ∈ Q, p ∣ P N k)).card ≤ Q.card * (N / z + 2)` (using our already verified `card_dvd_P_le_interval_bound` in `Covering.lean`!).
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
        f"A109905-W24-A{idx}",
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
        "wave": 24,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
