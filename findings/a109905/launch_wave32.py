"""Launch Wave 32: exactly 5 parallel OpenCode opencode/muse-ember-1.1-free#max agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_032"
W.mkdir(parents=True, exist_ok=True)

MODEL = "opencode/muse-ember-1.1-free#max"

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp algebraic report for Project A109905 Wave 32 Agent 1:
**Complete `Q_out` & `Q_ram` Structure for `q ∈ {11, 13, 17, 19, 23, 29, 31}` and Generalized `Q_out`-Free Progression Obstruction.**
Recall our Lean-verified theorems (213 total): `seven_not_dvd_sq_add_four`, `seven_dvd_P_iff_of_mod_two_five`, `Q_ram_prime_ge_five`, `Q_out_prime_ge_seven`.
1. Prove cleanly: for any prime `q`, `q` can belong to `Q_ram(N)` (i.e., `q ∣ N^2 + 4`) for some `N` **if and only if** `q ≡ 1 (mod 4)` (in particular, `q ∈ {3, 7, 11, 19, 23, 31}` never ramify!).
   Verify explicitly for `q = 11` (`Q_out` iff `N ≡ ±1, ±4 mod 11`) and `q = 19` (`Q_out` iff `N ≡ ±1, ±4, ±8, ±9 mod 19`).
2. **Global small-prime question:** For any `N` with `a(N) = 0`, we know `Q_out(N) ∩ {2, 3, 5} = ∅`. Can **ALL** primes `q ∈ {7, 11, 13, 17, 19, 23, 29, 31}` simultaneously be **inert** (neither `Q_in`, `Q_ram`, nor `Q_out`) for infinitely many `N`?
   Prove by CRT that YES: in fact, choosing `N ≡ a_q (mod q)` with `(a_q^2 + 4 / q) = -1` for each `q ≤ Y` (`Y = c log N`) yields infinitely many `N` with **`Q_out(N) ∩ [2, c log N] = ∅`**, forcing `Q_out(N) ⊆ {q > c log N}`!
   Also check: for such `N`, `N` is coprime to every `q ≤ c log N` (so `N` is `c log N`-rough, meaning **`|S(N)| ~ N/2`**, NOT `N/(loglog N)^2` — wait: if `2, 3` are excluded so `6 ∣ N`, pick `N ≡ 0 mod 6` and inert at all `5 ≤ q ≤ c log N`!).
3. Compute the exact density of `(N mod q)` that are in `Q_in ∪ Q_ram ∪ Q_out` for `q ≡ 1 (4)` vs `q ≡ 3 (4)` (`(q+3)/(2q)` vs `(q+1)/(2q)`? Check!).
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Programme B report for Project A109905 Wave 32 Agent 2:
**Exact Consequence of `P_5` at `z = N^{2/11}` vs `P_6` at `z = N^{1/22}` for `Q_out(N)` When `a(N) = 0`.**
Antigravity just numerically verified the exact DHR `κ = 2` DDE system (`σ_2, F_2, f_2`, `F_2(16) = f_2(16) = 1.000160` at `α_2 = 5.357727, β_2 = 4.266450`) and computed:
- At **`u = 8.5, v = 1.4`** (`z = D^{1/8.5} = N^{2/17}`, `y = D^{5/7}`): `2v + I(u, v) = 5.06502 < 6` (`0.935` margin for **`P_5`**!)
- At **`u = 5.5, v = 1.95`** (`z = D^{1/5.5} = N^{2/11}`, `y = D^{1/1.95}`): `2v + I(u, v) = 5.81614 < 6` (`0.184` margin for **`P_5`**!)
(Still tagged `CITATION_GAP` until `(α_2, β_2)` are interval-certified via adjoints + uniform Buchstab error!)
Assuming this `P_5` lower bound inside `S(N)` (`|H_5| ≥ c_5 N / (log N)^2` distinct `z`-rough `k ∈ S(N)` with `Ω(P_N(k)) ≤ 5`, `z = N^{2/11}`):
1. Derive the **exact localized reciprocal-sum lower bound**:
   `∑_{q ∈ Q_out ∩ [N^{2/11}, N/2]} 1/q ≥ (1 - o(1)) (c_5 / 2) / (log N)^2`
   (using our Lean-verified `card_hit_le_sum_inv_bound`!).
2. Derive the **exact lower bound on `|Q_out ∩ [N^{2/11}, N/2]|`**:
   compare `∑_{q ∈ Q_out^*} 1/q ≤ |Q_out^*| / z` ⇒ `|Q_out ∩ [N^{2/11}, N/2]| ≫ N^{2/11} / (log N)^2`!
   (Wait: check carefully! Since `P_5` uses `z = N^{2/11}` and `∑_{q ∈ Q_out^*} 1/q ≥ c'/ (log N)^2`, simply bounding `1/q ≤ 1/z` gives **`|Q_out^*| ≥ c' N^{2/11} / (log N)^2`**, NO `(log N)^{24/11}` loss — wait, why did W26 A3 have `(log N)^{24/11}`? Because `z = N^{1/22} / (log N)^{2/11}` from `D = N / (log N)^4`! Redo that exact `D = N / (log N)^4` exponent for `u = 5.5` and `u = 8.5`!)
3. Check the **exact `Ω`-pattern sharpening**: if `a(N) = 0` and `k ∈ H_5`, then `Ω(P_N(k)) ∈ {2, 3, 4, 5}`, and `minFac(P_N(k)) ≥ z = N^{2/11}` ⇒ `maxFac(P_N(k)) ≥ P_N(k)^{1/5}` (actually `maxFac ≥ z` and at least one factor `≤ N/2`). Does `P_5` vs `P_6` change the bipartite-graph no-go from W26 A4? (Be honest!)
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp Programme A analytic number theory report for Project A109905 Wave 32 Agent 3:
**Can Diamond–Halberstam / Greaves Weights Push DHR `κ = 2, μ = 2` From `5.06502` Below `5.000` (`P_5 → P_4` Inside `S(N)`)?**
Look at Antigravity's verified Python DHR `κ = 2` computation (at `α_2 = 5.357727, β_2 = 4.266450`, `F_2(16) = f_2(16) = 1.000160`):
- Plain Richert `2v + ∫_{1/u}^{1/v} (F_2(u(1-t))/f_2(u)) (1 - v t) (2/t) dt` hits global minimum **`5.06502` at `(u, v) = (8.5, 1.4)`** (`z = D^{1/8.5}`, `y = D^{5/7}`)!
- **Only `0.06502` separates us from `P_4` (`Ω(P_N(k)) ≤ 4`) uniformly for all `N ≥ N_0`!!**
- Note: a naive cap `w(t) = min(c_cap, 1 - t/V)_+` gave `-0.0653` (worse), and convex `w(t) = (1 - t/V)^2` gave `-0.3144` (much worse).
1. Explain **mathematically** why `min(c_cap, 1 - t/V)_+` and `(1 - t/V)^2` both failed to close the `0.06502` gap on `sum_{i=1}^5 w(t_i)` subject to `1/u ≤ t_i`, `∑ t_i ≤ 2`!
2. State the **exact** **Greaves (1982) / Diamond–Halberstam (1997, *JNT* 67) weighted-sieve mechanism** that strictly beats plain Richert for `κ = 2, μ = 2`:
   - In particular, **replacing `S(A_p, z)` by `S(A_p, p)` on `[z, y_0)`** (via Buchstab: `S(A_p, p)` only counts `a = p m` where `p` is the **SMALLEST** prime factor of `a`, so its sieve parameter is **`(1 - t)/t`** instead of `u(1 - t)`, and its main-term factor is **`(log z / log p)^2 = 1/(u t)^2`** instead of `1`!!)
   - **WAIT A SECOND!** Write out the EXACT Greaves / Diamond–Halberstam (`g(t)` weight on `p_1`, the smallest prime factor!) inequality for `Ω(a) ≤ 4` (`a ≤ D^2`), checking whether `S(A, z) - ∑_{z≤p<D^{0.4}} (1 - g(t)) S(A_p, p)` (NO: `S(A_p, p)` for `t_1 ∈ [1/u, 2/5]` covers `p_1`!) + a Richert weight for `p_2, p_3, p_4, p_5` closes the tiny **`0.06502`** gap!
3. Be strictly honest: label every uncomputed integral/table value as `CANDIDATE / NEEDS_NUMERICAL_CHECK` so Antigravity can verify it in Python next turn!
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous certification-architecture report for Project A109905 Wave 32 Agent 4:
**Turning DHR `κ = 2` `P_5` (`u = 8.5, v = 1.4 → 5.06502 < 6`) Into a Fully Unconditional, Zero-Black-Box Theorem!**
We just verified numerically that `(α_2, β_2) = (5.357727, 4.266450)` gives `F_2(16) = f_2(16) = 1.000160` and **`5.06502 < 6` (a massive `0.935` margin!)**!
To upgrade `P_5` from `CITATION_GAP` to **`PROVED` (zero black box)** like Wave 25–26's `P_6`:
1. List the **exact 4 self-contained components** required:
   - **(C1) Rigorous DHR `κ = 2` existence/uniqueness / bracketing theorem** (Diamond–Halberstam–Richert 1988, *J. Number Theory* 28, Thm 1–2): given ANY `(α, β)` with the exact adjoint inequalities `p_2` / `q_2` verified by interval arithmetic (say `α = 5.36, β = 4.27`!), prove that the resulting `F_2^+, f_2^-` satisfy `F_2(s) ≤ F_2^+(s)` and `f_2(s) ≥ f_2^-(s)`. (Double-check: are `(5.36, 4.27)` guaranteed admissible or do we need the exact `q_2` / `p_2` equations?)
   - **(C2) Rigorous interval enclosure of `σ_2(u), F_2(u), f_2(u)` on `[1, 8.5]`** using exact rational/interval quadrature (`mpmath.iv`) with explicit truncation error bounds (e.g., Euler–Maclaurin / Lipschitz bounds on each unit interval `[n, n+1]`).
   - **(C3) Rosser–Iwaniec / DHR combinatorial sieve main-term theorem** (`S(A, z) ≥ X V(z) (f_2(u) - ε)` and `S(A_p, z) ≤ X (ρ(p)/p) V(z) (F_2(u(1-t)) + ε)` uniformly for `u ∈ [1, 8.5]`, `D = N / (log N)^A` — note exact `ε` needed since our margin is a **huge `0.935`**!).
   - **(C4) `S(N)` specialization & `E_N` error term** (already **Lean-verified** in Wave 24–26: `card_non_survivor_dvd_ge_z_le`, `not_dvd_P_sq_of_ram_simple`, `richert_omega_bound_real`!).
2. Estimate the **exact `ε` tolerance**: if `|F_2 - F_2^+| ≤ ε` and `|f_2 - f_2^-| ≤ ε`, what is the maximum `ε` that keeps `2v + I(u, v) < 6` at `(u, v) = (8.5, 1.4)`? (Show the clean first-order sensitivity derivative!)
3. Conclude honestly: compare how realistic it is to formalize **(C2)+(C4)** in Lean 4 vs **(C1)+(C3)** (Rosser–Iwaniec `κ = 2` sieve proof in Lean 4!).
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete, zero-`sorry`, zero-`native_decide` Lean 4 blueprints (Mathlib v4.36.0) for **4 clean theorems** (Wave 32, crossing **217** audited theorems!):
1. **`eleven_not_dvd_sq_add_four`**: `∀ N : ℕ, ¬ (11 ∣ N ^ 2 + 4)`.
2. **`nineteen_not_dvd_sq_add_four`**: `∀ N : ℕ, ¬ (19 ∣ N ^ 2 + 4)`.
3. **`not_dvd_sq_add_four_of_mod_four_eq_three`**: **GENERAL THEOREM!**
   For any prime `q : ℕ` with `q % 4 = 3` and any `N : ℕ`, `¬ (q ∣ N ^ 2 + 4)`!
   (Proof strategy: `N^2 + 4 ≡ 0 (mod q)` in `ZMod q` implies `(N : ZMod q)^2 = -4 = -(2^2)`, and since `q ≠ 2`, `(N * 2⁻¹)^2 = -1`, contradicting `ZMod.exists_sq_eq_neg_one_iff`!)
   (Wait: once we have this general theorem, `seven_not_dvd_sq_add_four`, `eleven_not_dvd_sq_add_four`, `nineteen_not_dvd_sq_add_four`, `twentythree_not_dvd_sq_add_four` are ALL 1-line corollaries!)
4. **`survFactor_dvd_prime_le`**: for any `n p : ℕ` with `2 ≤ n`, `p.Prime`, `p ∣ n`, and `5 ≤ p`:
   `p - 2 ≤ survFactor n` (hence `survFactor n ≤ B → p ≤ B + 2`, the foundational Wave 31 A2 theorem!).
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
        f"A109905-W32-A{idx}",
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
        "wave": 32,
        "model": MODEL,
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
