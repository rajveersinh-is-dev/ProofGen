"""Launch Wave 29: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_029"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 29 Agent 1:
**Exact Structure of `6 | N` Distance-`6r` Collisions & Even-`N` Quadratic-Form Genus Obstructions.**
Recall our Lean-verified theorems (201 total):
- `gcd_P_shift_dvd`: `gcd(P_N(k), P_N(k+d)) | d^2 (N^2 + 4 - d^2)` in `Z`.
- `gcd_P_six_mul_step_dvd`: for `N = 6t`, `gcd(P_{6t}(6j), P_{6t}(6(j+1))) | 9t^2 - 8`.
- `P_six_mul_mid_eq`: `P_{6(2t+1)}(6t) = P_{6(2t+1)}(6(t+1)) = 9(2t+1)^2 - 8`.
1. For `N = 6t`, `k = 6j`, `d = 6r` (`0 <= j <= j + r <= t`), prove cleanly:
   - `P_{6t}(6(j+r)) - P_{6t}(6j) = 36 r (t - 2j - r)`.
   - Writing `M_r = 9 t^2 + 1 - 9 r^2`, show exactly when a prime `q | r` can divide `g_{j,r} = gcd(P_{6t}(6j), P_{6t}(6(j+r)))` (recall our W28 counterexample `t=12, r=7, j=2`: `P_{72}(12)=721, P_{72}(54)=973, gcd=7, M_7=856, gcd(r,t)=1`!). Specifically derive the exact congruence criterion on `(q, t, j, r)` for `q | r` AND `q | g_{j,r}` (Hint: `q | P_{6t}(6j) = 36j(t-j)+1` requires `χ_{9t^2+1}(q) = +1` and `q ∤ 6t`!).
2. For even `N = 2m`, `P_{2m}(k) = (m^2 + 1) - (m - k)^2`. Derive the exact **quadratic reciprocity / mod-8 / genus-character** restriction on odd primes `q | P_{2m}(2j)` (for `4 | N` vs `N ≡ 2 (mod 4)`):
   - When `m` is odd (`N ≡ 2 (mod 4)`), `P_{2m}(2j) ≡ 1 (mod 4)` (Wait: verify `m^2 + 1 - (m - 2j)^2`: `m^2 + 1 ≡ 2 (4)`, `(m-2j)^2 ≡ 1 (4)`, so `2 - 1 ≡ 1 (4)`! Check `mod 8` too!).
   - When `m` is even (`4 | N`), `P_{2m}(2j) ≡ 1 (mod 4)` AND check `mod 8`!
   - Does `P_{2m}(2j) ≡ 1 (mod 4)` restrict the *individual* prime factors `q | P_{2m}(2j)`? (No — pairs of `3 mod 4` primes multiply to `1 mod 4` — prove the exact parity constraint on the number of `3 mod 4` prime factors of `P_{2m}(2j)` counted with multiplicity!)
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 29 Agent 2:
**Global Valuation / Product Inequality for `∏_{k ∈ S(N)} P_N(k)` When `a(N) = 0`.**
Suppose `N` is sufficiently large with `a(N) = 0`. Let `S(N)` be the survivor set (`1 ≤ k ≤ ⌊N/2⌋`, `gcd(P_N(k), N) = 1`).
Careful! Our Lean-verified `smallest_prime_factor_le_half` proves `minFac(P_N(k)) ≤ N/2` (for even `N ≥ 4`), NOT `maxFac(P_N(k)) ≤ N/2`! (For example, `P_{30}(12) = 217 = 7 · 31` has `minFac = 7 ≤ 15` and `maxFac = 31 > 15`!)
1. Compute the exact asymptotic of `log ∏_{k ∈ S(N)} P_N(k)`:
   show it equals `2 |S(N)| log N - c |S(N)| + o(|S(N)|)` (give the exact constant `c` from `∫_0^{1/2} log(x(1-x)) dx`!).
2. Decompose `log ∏_{k ∈ S(N)} P_N(k) = ∑_{q ∈ Q_out(N)} v_q(∏_{k ∈ S(N)} P_N(k)) log q`.
   Using `ρ_N(q^e) ≤ 2` (for odd `q ∤ D_N`, `D_N = N^2 + 4`), upper-bound `v_q` separately in the three ranges:
   - `q ∈ [7, N/2]`: `v_q ≤ 2 |S(N)| / (q - 1) + O(log N)` (or carefully track the exact root-spacing bound for `k ∈ S(N)`!).
   - `q ∈ (N/2, N^2/4 + 1]`: `v_q ≤ 2` (in fact `≤ 1` for `q > N` except for `q^2 | P_N(k)`!).
3. Subtract the contribution of `q ∈ Q_out ∩ [7, z]` (`z = N^{1/22}`) and compare with `2 |S(N)| log N`:
   what exact unconditional lower bound on `∑_{q ∈ Q_out ∩ (z, N/2]} (log q) / q` (or on `∑_{q ∈ Q_out ∩ (z, N^2/4]} v_q log q`) follows?
   Check whether this beats our Wave 26 `P_6` bound `∑_{q ∈ Q_out ∩ [z, N/2]} 1/q ≫ 1/(log N)^2` — and check honestly whether `Q_out = {all split primes ≤ N/2}` trivially satisfies it!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 29 Agent 3:
**Can DHR `κ = 2` Weighted Sieves (Richert vs Greaves / Diamond–Halberstam) Push Uniform-in-`N` `P_N(k)` From `P_6` to `P_5` or `P_4`?**
Recall our verified baseline:
- **Zero-black-box Brun combinatorial sieve** (`κ = 2, D = N^{1-ε}`, `P_N(k) ≤ N^2/4`, so `μ = 2`): Wave 25–26 proved **`P_6`** inside `S(N)` (`s = 22, α = 0.50`).
- **Plain Richert + Brun `P_5` is impossible:** Lean-verified `richert_ideal_min_eq` gives `ϖ_id,min(σ) = 2 log(σ+1) + 2 = 6.8847 > 6` at `σ ≥ 10.5`.
- **DHR `κ = 2`** (Diamond–Halberstam–Richert, *A Higher-Dimensional Sieve Method*, Table 17.1) has published constants **`α_2 ≈ 5.357727, β_2 ≈ 4.266450`**.
1. Check **plain Richert weights** with DHR `κ = 2` (`s = 2(β_2 + η) ≈ 8.6` or optimal `s* = 2σ + 1`? WAIT: check carefully! For `D = N^{1-ε}`, `P_N(k) ≤ N^2/4 = D^{2+ε'}`: with `z = D^{1/s}`, `P_N(k) ≤ z^{2s + ε''}`, and the DHR lower bound requires `u = s ≥ β_2 ≈ 4.2665`, so `σ = s/2`? NO — check exact variable normalization `v = 1/u` vs `s` so we don't confuse `μ s` and `s`!).
   Compute cleanly the exact `λ = μ s / ...` and `∫_α^1 (F_2(s(1-t))/f_2(s)) (1 - α/t) dt` (Wait: remember `P_N(k) ≤ D^{2+ε'}` gives `α_max = 1` and `s_min > β_2`!), and report whether plain Richert + DHR `κ = 2` yields **`P_5`** (`Ω ≤ 5`) or even **`P_4`** (`Ω ≤ 4`)!
2. Compare against **Greaves' / Diamond–Halberstam's weighted sieve** (piecewise linear / logarithmic weight replacing `1 - α/t` with `g(t) = ...`): in `κ = 2`, degree `2` (or degree `1` linear pairs), does replacing plain Richert weights by Greaves/DH weights gain a full integer (from `P_5` to `P_4`, or `P_6` to `P_5` under Brun)?
3. Clearly tag every DHR constant used as `CITATION_GAP` unless derivable from the DDE system `u F_2'(u) = 2 f_2(u-1)`, `u f_2'(u) = 2 F_2(u-1)` (and write down the EXACT boundary/normalization equations for `f_2, F_2`!).
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous literature-and-barrier analysis for Project A109905 Wave 29 Agent 4:
**Why `n^2 + 1` Admits `P_2` (Iwaniec 1978) While Uniform-in-`N` `P_N(k) = k(N-k)+1` Stalls at `P_6` (Brun) / `P_5` (DHR `κ=2`).**
Let `P_N(k) = k(N-k)+1` for `1 ≤ k ≤ ⌊N/2⌋`, discriminant `D_N = N^2 + 4`.
Compare the three regimes side by side:
1. **Fixed quadratic `n^2 + 1` (`1 ≤ n ≤ X`):** Iwaniec (1978) proves `P_2` infinitely often (using `κ = 1` linear sieve because `∑_{p ≤ z} χ_{-4}(p)/p = O(1)`, plus level of distribution `θ > 1/2` from Weil/Hooley-type bilinear dispersion bounds on `n^2 + 1 ≡ 0 (mod d)`!).
2. **Single varying quadratic `P_N(k)` with `κ = 1` vs `κ = 2`:**
   - Why can't we get `κ = 1` uniformly in `N`? Check the exact size of `∑_{p ≤ z} χ_{N^2+4}(p)/p`: even under **GRH**, `∑_{p ≤ z} χ_D(p)/p = O(loglog D)` (or `O(1)` only for `z ≥ (log D)^2`? Wait: check the tail!). Unconditionally, **Siegel zeros** or CRT alignment can make `χ_{N^2+4}(p) = +1` for all `p ≤ c log N`, inflating `V(z)` by `(loglog N)` — wait, **does `(loglog N)` actually inflate `κ` from `1` to `2`?!**
   - **STOP AND CHECK THIS!!** In the Iwaniec/DHR sieve condition `∏_{w ≤ p < z} (1 - ρ_N(p)/p)^{-1} ≤ (log z / log w)^κ (1 + L / log w)`:
     If `χ_{D_N}(p) = +1` for ALL `p ∈ [w, c log N]`, then `∏_{w ≤ p < c log N} (1 - 2/p)^{-1} ≈ (log(c log N) / log w)^2`!!
     So **`κ = 1` literally fails unconditionally for small `w`**, forcing `κ = 2` unless you absorb `p ≤ (log N)^A` into `w` (or prove a uniform short-interval character-sum bound)!
3. **Level of distribution `θ` for `P_N(k)` (`1 ≤ k ≤ ⌊N/2⌋`):**
   - Trivially `θ = 1 - ε` (`D = N^{1-ε}`, because `|r_d| ≤ ρ_N(d) ≤ 2^{ω(d)}`).
   - Can **Hooley/Iwaniec dispersion** or **Duke–Friedlander–Iwaniec (DFI)** push `D` past `N` (say `D = N^{1+δ}`)? Explain precisely why `k` runs only up to `⌊N/2⌋` (NOT `N^2`!), so `d > N` means `k` covers less than half a residue class mod `d`, requiring **equidistribution of roots of `k^2 - Nk - 1 ≡ 0 (mod d)` in short intervals `[1, N/2]`** (Hooley's `1978` / DFI `1995` regime for fixed `D`, vs varying `D_N = N^2 + 4`!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 substantive algebraic theorems** (Wave 29, crossing **205** audited theorems!):
1. **`cyclotomic_two_mul_odd_eq`**: for any odd `m : ℕ` (`Odd m`), in `ℤ[X]`:
   `Polynomial.X ^ (2 * m) + 1 = ∏ d ∈ m.divisors, Polynomial.cyclotomic (4 * d) ℤ`.
   (Proof strategy: apply `Polynomial.X_pow_sub_one_eq_prod_cyclotomic` to `4 * m` and `2 * m`! Every divisor of `4 * m` either divides `2 * m` or equals `4 * d` for some `d ∣ m` because `m` is odd! Factor `X^(4*m) - 1 = (X^(2*m) - 1) * (X^(2*m) + 1)` and cancel the nonzero-divisor `X^(2*m) - 1` in the integral domain `ℤ[X]`!)
2. **`P_six_mul_mid_eq_right`**: for all `t : ℕ` with `1 ≤ t`,
   `P (6 * (2 * t + 1)) (6 * (t + 1)) = 9 * (2 * t + 1) ^ 2 - 8`.
3. **`P_six_mul_diff_eq`**: for all `t j r : ℕ` with `j + r ≤ t`,
   `(P (6 * t) (6 * (j + r)) : ℤ) - (P (6 * t) (6 * j) : ℤ) = 36 * (r : ℤ) * ((t : ℤ) - 2 * (j : ℤ) - (r : ℤ))`.
4. **`gcd_P_six_mul_r_dvd_of_coprime`**: for all `t j r : ℕ` with `j + r ≤ t`,
   if `Nat.Coprime (P (6 * t) (6 * j)) (6 * t)` and `Nat.Coprime (Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r)))) r`, then
   `(Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r))) : ℤ) ∣ 9 * (t : ℤ) ^ 2 + 1 - 9 * (r : ℤ) ^ 2`.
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
        f"A109905-W29-A{idx}",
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
        "wave": 29,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
