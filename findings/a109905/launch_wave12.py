"""Launch Wave 12: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_012"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, crystal-clear proof of the **multi-block Brun lower-bound Möbius inequality** AND its exact `V(z_j)` cancellation for Project A109905 Wave 12 Agent 1:
Let `P_1, ..., P_J` be pairwise disjoint finite sets of primes, `P = bigcup_{j=1}^J P_j`, and for each subset `S ⊆ P` write `S_j = S ∩ P_j` and `s_j(S) = ∑_{i=1}^j |S_i|` (with `s_0 = 0`, `t_0 = -1`).
Fix `b ≥ 1` and set `t_j = 2b - 1 + 2(j - 1)` for `j = 1, ..., J` (odd, strictly increasing by 2).
Define `χ⁻(T) := ∀ j ∈ {1..J}, s_j(T) ≤ t_j`.
1. Prove rigorously (by partitioning `{T ⊆ S : ¬ χ⁻(T)}` by its UNIQUE *first failing index* `j ∈ {1..J}`):
     `∑_{T ⊆ S, χ⁻(T)} (-1)^{|T|} = 1_{S = ∅} - ∑_{j=1}^J ∑_{T ∈ F_j(S)} (-1)^{|T|}`,
   where `F_j(S) = {T ⊆ S : (∀ i < j, s_i(T) ≤ t_i) ∧ s_j(T) ≥ t_j + 1}`.
2. For each `j`, split `T = A ⊔ B ⊔ C` with `A ⊆ S_{<j}`, `B ⊆ S_j`, `C ⊆ S_{>j}`:
   - `∑_{C ⊆ S_{>j}} (-1)^{|C|} = 1_{S_{>j} = ∅}` (which is `≥ 0`!).
   - For fixed `A` with `s_{j-1}(A) ≤ t_{j-1}`, put `K = t_j + 1 - s_{j-1}(A)`. Check `K ≥ (t_j + 1) - t_{j-1} = 2 ≥ 1`!
   - By `brun_single_block_mobius_nonneg` (already Lean-verified!), `∑_{B ⊆ S_j, |B| ≥ K} (-1)^{|B| - K} ≥ 0`.
   - Since `(-1)^{|A| + |B|} = (-1)^{|A| + K} · (-1)^{|B| - K} = (-1)^{t_j + 1} · (-1)^{|B| - K} = +(-1)^{|B| - K}`, every inner sum is `≥ 0`!
   - Therefore `∑_{T ∈ F_j(S)} (-1)^{|T|} ≥ 0` for all `j`, hence `∑_{T ⊆ S, χ⁻(T)} (-1)^{|T|} ≤ 1_{S = ∅}`!
3. Apply the EXACT same `F_j(P)` partition to weighted products `w(T) = ∏_{q ∈ T} p_q` (`p_q ∈ [0, 1)`):
   show `∑_{C ⊆ P_{>j}} (-1)^{|C|} w(C) = ∏_{q ∈ P_{>j}} (1 - p_q) = V(z_j)`,
   and check the exact sign + bound on `∑_{B ⊆ P_j, |B| ≥ K} (-1)^{|B| - K} w(B)`!
   (Wait: check carefully! For `A`, we have `(-1)^{|A|}` inside `∑_A`, so we take absolute value `|∑_A (-1)^{|A|} w(A) · (∑_{|B|≥K} ...)| ≤ ∑_A w(A) · (X_j^K / K!)` — check that `|∑_{|B|≥K} (-1)^{|B|-K} w(B)| ≤ ∑_{|B|=K} w(B) ≤ X_j^K / K!` holds for ALL `p_q ∈ [0, 1)`!)
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, honest Markdown report for Project A109905 Wave 12 Agent 2:
**Chen (1978) / Pan (1978) Exact BV-Only Upper-Bound Functional for Twin Primes & A109905 Pairs (25.0% -> 25.5%).**
We know BV level `θ = 1/2` gives `4 = 2/θ` (`25.0%` global density for A109905, flat under 1-step Buchstab).
Check precisely:
1. State the exact switching/weighting identity of **Chen (1978)** (*Sci. Sinica* 21:421–430) that improves the twin-prime upper-bound constant from `8 C_2` (`4 · S`) to `7.8342 C_2` (`3.9171 · S`) using BV level `1/2` (or clarify if Chen 1978 used **Pan's mean-value theorem / Halberstam–Richert Ch. 9**!).
2. Recall the exact **Selberg–Buchstab–Chen inequality** (e.g., for `A = {(ap+b)/c : p ≤ k_1 X, p ≡ 1 (mod k_1)}`):
     `S(A, P, z) ≤ S(A, P, X^{1/10}) - (1/2) ∑_{X^{1/10} ≤ q < X^{1/3}} S(A_q, P, X^{1/10}) - (1/2) ∑_{X^{1/3} ≤ q < X^{1/2}} S(A_q, P, X^{1/10}) + ...`
   Wait: that `(1/2)` weight is Chen's **lower** bound for `p + 2 = P_2`! What is the exact **upper** bound weight for `p + 2` *prime*?
   Write out the exact mechanism (counting primes `p + 2` via `1_{p+2 prime} ≤ 1_{gcd(p+2, P(z)) = 1} - (1/2) ∑ ...`? No, if `p+2` is prime it has NO factor `q < z` at all, so the extra subtraction must come from switching `S(A, P, z)` to `#{q_1 q_2 - b prime}` for `q_1, q_2` in a narrow box, OR upper-bounding the `P_2` terms with a sieve!).
3. Check rigorously whether ANY part of Chen's 1978 upper-bound constant `7.8342` (specifically: `7.8342 / 2 = 3.9171`!) is genuinely known unconditionally under **standard BV (`θ = 1/2`) alone**, and whether it transfers to `A = {(ap+b)/c : p ≤ k_1 X, p ≡ 1 (mod k_1)}` with `k_1, k_2 ≤ (log X)^2`. Mark every step `PROVED`, `CANDIDATE`, or `CITATION_GAP`.
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, ORIGINAL Markdown proof report for Project A109905 Wave 12 Agent 3:
**Theorem PD-Effective: Can We Make the Unconditional Positive Lower Density of A109905 *EFFECTIVE* (Eliminating Siegel Zeros via Page's Theorem)?**
Recall **Theorem PD-1D-BV** (`liminf #{n ≤ X : a(n) > 0} / X ≥ 1/4 = 25.0%`) uses Siegel–Walfisz (`X_0` INEFFECTIVE because of possible Siegel zeros of `L(s, χ)`!).
Now try to prove an **EFFECTIVE** unconditional theorem:
  *There exist explicitly computable absolute constants `c_eff > 0` and `X_0` such that for all `X ≥ X_0`, `#{n ≤ X : a(n) > 0} ≥ c_eff · X`!*
Use **Page's theorem** (1935, completely effective!):
- For any `X ≥ X_0` and `Q = (log X)^2`, among ALL primitive real characters `χ mod q` with `q ≤ Q`, there is **AT MOST ONE** exceptional character `χ_1 mod q_1` with a real zero `β_1 > 1 - c_0 / log Q` (`c_0 > 0` explicit!).
- All other characters `χ mod q` (`q ≤ Q`, `q_1 ∤ q`) obey an **effective** zero-free region and hence an **effective** prime number theorem in APs:
    `π(Y; q, 1) = li(Y) / φ(q) + O_eff(Y exp(-c_1 √(log Y)))`!
- **NOW LOOK AT OUR A109905 INDEX SET `k = Q_r m ≤ K = ⌊(log X)^2⌋`:**
  1. **First moment (effective!):** Drop from `{1 ≤ m ≤ M}` every `m` such that `q_1 ∣ Q_r m`! Wait: what if `q_1 ∣ Q_r` (small `q_1 ≤ p_r`)? Then either (a) verify numerically (finitely many `q_1 ≤ p_r`, explicitly computable!) that no `L(s, χ)` for `q_1 ≤ p_r` has a real zero `> 1 - c_0 / log Q` — wait, `log Q → ∞`, so even for fixed `q_1`, `1 - c_0 / log Q → 1`! So for fixed `q_1 ≤ p_r`, `β_1 < 1` is bounded away from `1` effectively (actually we can just drop the single prime dividing `q_1` from `Q_r`, or use the effective zero-free bound `L(s, χ) ≠ 0` on `σ ≥ 1 - c / √q_1` for `q_1 ≤ p_r`!).
     If `q_1 > p_r`, dropping all `m` with `q_1 ∣ m` removes only a fraction `1/q_1 < 1/p_r` of the index set `m ≤ M`!
  2. **Second moment (effective!):** What about Bombieri–Vinogradov? WAIT — is Bombieri–Vinogradov **effective** or **ineffective**?!
     **CHECK!** Standard BV IS ineffective because of Siegel zeros `q_1 ≤ (log X)^A`! **HOWEVER**, **Page/Elliott/Bombieri effective BV** excludes moduli `q` divisible by the single exceptional modulus `q_1`! Wait: inside `S(A, P, z)` for `A = {a p + b : p ≤ k_1 X, p ≡ 1 (mod k_1)}`, we sift by primes `q ≤ z = X^{1/4}/(log X)^{B/2}` — **if `q_1` is divisible by a prime `p* ≤ z`**, we simply **OMIT the single prime `p*`** (or all primes dividing `q_1`!) from the sifting set `P(z)`!!
     Since `q_1` is squarefree (odd part) and `q_1 ≤ (log X)^A`, omitting `q_1` from `G(z)` only multiplies the upper bound by `q_1 / φ(q_1)`? Wait: **if `p*` is tiny (say `p* = 3`), omitting `p*` multiplies by at most `2` (or if `p*` is huge, `p*/(p*-1) ≈ 1`), and in fact `q_1 / φ(q_1) ≪ loglog q_1` — wait, could `q_1` be `P_t#`? No, if `q_1 ∣ Q_r`, we already omit the primes of `q_1` from `Q_r`? No, if `q_1` is large (`q_1 ≫ 1`), wait — `∏_{p | q_1} (1 - 2/p)^{-1}` is at most `(loglog q_1)²`! Even better: for `k_1` with `q_1 ∤ k_1`, we only need to omit a **single** prime `p* ∣ q_1` so that `q_1 ∤ k_1 d` for ALL `d | P(z)`!!
     **OH!! MY GOD, CHECK THAT!!**
     Since `q_1` is a primitive modulus (hence `q_1 ≥ 3`), pick **ANY** prime `p*` (or prime power `p*^e || q_1`) such that `p* ∤ k_1`. Omit **`p*`** from `P(z)`! Then `p*^e ∤ k_1 d` for ALL `d | P(z)`, hence **`q_1 ∤ k_1 d` for ALL `d | P(z)`!!**
     What does omitting a SINGLE prime `p*` cost in the Selberg upper bound `1 / G(z)`?!
     At most a factor of `(p* - 1) / (p* - 2) ≤ 2` (for `p* ≥ 3`; and for `p* = 2`, we already omit `2`!)!!
     So **`4` becomes at most `8`**, giving an **EFFECTIVE** unconditional global lower density **`≥ 1/8 = 12.5%` (or `1/4 = 25.0%` if `p* > p_r`!)** for ALL `X ≥ X_0` (explicitly computable `X_0`!!) — **100% IMMUNE TO SIEGEL ZEROS!!**
  3. **VERIFY EVERY SINGLE DETAIL OF THAT `p*`-OMISSION TRICK!** Does an **effective** Bombieri–Vinogradov theorem excluding multiples of `q_1` exist (or does it have a small gap at `q_1 ≤ X^{1/2}` vs `q_1 ≤ (log X)^A`)? Note: **Siegel's** ineffective `q_1` only enters for `q_1 ≤ (log X)^A`! Wait: the effective large-sieve proof of BV (Gallagher 1967 / Davenport Ch. 28) is **100% effective** except for the single Page exceptional zero `χ_1 mod q_1` with `q_1 ≤ (log X)^B` (when `β_1 > 1 - c / log q_1`)! So omitting ONE prime `p* ∣ q_1` makes `χ_1` non-principal/non-imprimitive? Wait: `q_1 ∤ q` ensures `χ_1` does NOT induce ANY character mod `q`, hence **ALL** characters mod `q = k_1 d` are free of the Page zero `β_1`!!
  **CHECK IF `p* = 2` CAN HAPPEN (`q_1 = 4 · q_1'`), AND CHECK IF `q_1` HAS `β_1` IN `L(s, χ)` FOR `q ≤ X^{1/2}`!**
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown report for Project A109905 Wave 12 Agent 4:
**Multi-Exponent Periodic Immunity on `n = 2^a 3^b 5^c` & Refined Programme B Barriers.**
Waves 2–3 proved completely (and Lean-verified) that on `n = 2 · 3^b`, the primes `{5, 7, 11, 13}` can NEVER all be simultaneously immune (since `7` and `13` are complementary mod 3), and `q = 5` is immune iff `b` is even.
Generalize this rigorously to the two-parameter family `n = 2 · 3^b · 5^c` (`b, c ≥ 1`):
1. Compute the exact congruence `n^2 + 4 ≡ 4 · 9^b · 25^c + 4 (mod q)` for `q ∈ {7, 11, 13, 17, 19}`!
   - Check the exact multiplicative orders `ord_q(9)` and `ord_q(25)` mod each `q` (note: `ord_7(9) = 3, ord_7(25) = 3`; `ord_11(9) = 5, ord_11(25) = 5`; `ord_13(9) = 3, ord_13(25) = 2`; `ord_17(9) = 8, ord_17(25) = 8`; `ord_19(9) = 9, ord_19(25) = 9` — verify each one by hand!).
2. Prove (by exact residue arithmetic mod `3` and mod `2`, no search!) whether `7` and `13` remain impossible to kill simultaneously for some `(b, c)` — OR whether the extra factor `25^c` breaks the `7`-vs-`13` complementarity!
   (Check `q = 7`: `9 ≡ 2, 25 ≡ 4 = 2^2 (mod 7)` so `9^b · 25^c ≡ 2^{b + 2c} (mod 7)`! Check `q = 13`: `9 ≡ 9, 25 ≡ -1 (mod 13)` so `4 · 9^b · (-1)^c + 4 (mod 13)` — compute explicitly for `c = 0, 1` and `b = 0, 1, 2 (mod 3)`!)
3. Derive a clean general theorem on when `2^a 3^b 5^c` can be a zero of A109905 via Horn I-bis:
   `Q_in = {2, 3, 5}` (size 3!), so `|Q_ram| ≤ log_5(n^2 + 4) = O(log n)` while `|Q_out| ≫ n^{1/5} / (log n)^{8/5}` (DHR) or `≫ n^{1/11} / (log n)^{14/11}` (self-contained Brun!).
   Hence NO fixed prime-support family `S = {p_1, ..., p_t}` can rely on `Q_in` or `Q_ram` for more than `O(log n)` covering primes!
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO sorry, NO native_decide) for:
1. brun_multi_block_mobius_le: given pairwise disjoint finite sets `P : Fin J → Finset α` and `b : ℕ` with `1 ≤ b`,
   define `t j := 2 * b - 1 + 2 * j` (0-indexed `j : ℕ`),
   `chiMinus T := ∀ j : Fin J, (∑ i ∈ Finset.univ.filter (· ≤ j), (T ∩ P i).card) ≤ t j.val`,
   and prove for every `S ⊆ Finset.univ.biUnion P`:
     `∑ T ∈ S.powerset.filter chiMinus, (-1 : ℤ) ^ T.card ≤ if S = ∅ then 1 else 0`.
   (Use the exact first-failing-index partition `F_j(S)` + our already-verified `brun_single_block_mobius_nonneg`!)
2. effective_omission_cost_le_two: for any prime `p : ℕ` with `3 ≤ p` (in `ℚ`),
   `((p : ℚ) - 1) / ((p : ℚ) - 2) ≤ 2`!
   (Exact 1-line lemma backing Theorem PD-Effective's single-prime `p*` omission cost!)
3. effective_density_bound_one_eighth: if `c₁ : ℚ` satisfies `1/8 ≤ c₁` and `p* ≥ 3`, then `(1/4) * ((p* - 2)/(p* - 1)) ≥ 1/8`!
4. pow_order_two_three_five_mod_seven: for any `b c : ℕ`,
   `(2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 2 ^ (b + 2 * c) + 4 [MOD 7]`!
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
        f"A109905-W12-A{idx}",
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
        "wave": 12,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
