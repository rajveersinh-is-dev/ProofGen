"""Launch Wave 19: exactly 5 parallel OpenCode subquadratic/subq-savant-1.4#high agents."""

import concurrent.futures
import json
import subprocess
import time
from pathlib import Path

ROOT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen")
W = ROOT / "findings" / "a109905" / "waves" / "WAVE_019"
W.mkdir(parents=True, exist_ok=True)

PROMPTS = {
    1: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, completely rigorous Markdown proof for Project A109905 Wave 19 Agent 1:
**Extending Unconditional Elimination Beyond `survFactor n <= 9` to `survFactor n <= 15` (`|S(n)| <= 7`)!**
Recall in ProofGen we ALREADY **Lean-verified** (`no_zero_with_survFactor_le_nine`, std axioms only):
  `forall n > 0, a n = 0 -> n notin {1, 6, 30, 54} -> 10 <= survFactor n` (and `5 <= (survFactor n - 1 + 1_{4|n})/2`).
Now extend the exact same multiplicative-factor analysis to `survFactor n <= 15`:
1. **Unconditional prime and valuation bounds (`PROVED`):** Prove for ALL `n >= 1` with `survFactor n <= 15`:
   - `p | n ==> p <= 17` (since `p - 2 <= 15 ==> p <= 17`).
   - `v_2(n) <= 4` (`2^4 = 16 > 15`).
   - `v_3(n) <= 3` (`3^3 = 27 > 15`).
   - `v_5(n) <= 2` (`3 * 5 = 15 <= 15`, `3 * 25 = 75 > 15`!).
   - `v_7(n) <= 1` (`5 * 7 = 35 > 15`), `v_{11}(n) <= 1`, `v_{13}(n) <= 1`, `v_{17}(n) <= 1`.
2. **Exact odd-support enumeration (`PROVED`):** List ALL odd supports `P subset {3, 5, 7, 11, 13, 17}` with `prod_{p in P} (p - 2) <= 15` (including `{3, 5, 7}` since `1 * 3 * 5 = 15 <= 15`!!), and compute the exact maximum `n` achieved on each support (note: `P = {3, 5, 7}` forces `v_2 <= 1, v_3 <= 1, v_5 = v_7 = 1`, giving `max n = 2*3*5*7 = 210`!).
   Check `P = {3, 5}` (`v_5 = 2` gives `3*5 = 15`, so `v_2 <= 1, v_3 <= 1`, max `n = 2*3*25 = 150`; `v_5 = 1` gives `2^{v_2-1}*3^{v_3-1} <= 5`, max `n = 4*9*5 = 180` or `8*3*5 = 120` — wait, `2^1 * 3^1 = 6 > 5`, `2^2 * 1 = 4 <= 5` gives `8*3*5 = 120`, `2^1 * 3^1`? No, `2^0 * 3^1 = 3 <= 5` gives `2*9*5 = 90`, `1*3^1 = 3` gives `9*5 = 45` — CHECK `n = 270 = 2*27*5`? `survFactor(270) = 1*9*3 = 27 > 15`!).
3. **Check `|S(n)|` boundary:** What is the exact implication for `a(n) = 0, n notin {1, 6, 30, 54}` once `survFactor n <= 15` is cleared? (`16 <= survFactor n`, and since `16` is even -> `4 | n`, `|S(n)| >= 8`!)
End with a 3-line summary.""",
    2: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, quantitative Programme B report for Project A109905 Wave 19 Agent 2:
**Exact Survivor & Covering-Budget Analysis at `N = P_10# = 6,469,693,230` (Using Primorial Horn I-bis!).**
Notice `P_9# = 223,092,870 < 10^9 < 6,469,693,230 = P_10#`.
For `N = P_10# = prod_{p <= 29} p`:
1. **Exact `|S(N)|`:** Compute `N_N = prod_{3 <= p <= 29} (p - 2)` and `|S(N)| = (N_N - 1)/2` (`4 ∤ P_10#`), verifying the exact fraction `|S(N)| / N`. (Note `Q_in = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}`, `|Q_in| = 10`!)
2. **Exact `Q_ram` upper bound:** Since `∏_{q in Q_ram} q <= N^2 + 4` and `gcd(P_10#, N^2+4) = 2`, every prime `q in Q_ram` is `q >= 31` AND `q == 1 (mod 4)`! Compute how many primes `q >= 31, q == 1 (mod 4)` fit in `prod q <= P_10#^2 + 4 ~ 4.19 * 10^{19}`! (Check `37*41*53*61*73*89*97*101*109*113`.)
3. **Exact `Q_out` burden:** Compute the CRT survival probability of `Q_ram` (`prod_{q in Q_ram} (1 - 1/q)`) and the exact remaining survivor count `|S(N)| * prod_{q in Q_ram} (1 - 1/q)` that `Q_out` (primes `q >= 31`, `q nmid N^2+4`, `chi_D(q) = +1`) MUST cover!
4. **Compare with `sum_{31 <= q <= N/2, chi_D(q) = +1} 1/q`:** By Mertens, `sum_{31 <= q <= N/2} 1/q = ln(ln(N/2)) - ln(ln 31) + O(1)` (~ `3.09 - 1.23 = 1.86`). Half of those are split, giving expected `sum 1/q ~ 0.93` — so `prod (1 - 2/q) ~ exp(-1.86) ~ 0.156`! Multiply by `|S(N)|` (`~ 2 * 10^8`!): **expected uncovered survivors even after ALL primes `q <= N/2`!** Verify carefully and label heuristic vs exact!
End with a 3-line summary.""",
    3: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a brutally honest literature & structural audit for Project A109905 Wave 19 Agent 3:
**Do Modern Two-Variable Prime Theorems (Friedlander–Iwaniec, Heath-Brown, Maynard 2020, Merikoski) Apply to `P_N(k) = k(N-k)+1`?**
Write `P_N(k) = (m^2 + 1) - j^2` (for `N = 2m`) or `4 P_N(k) = (N^2 + 4) - x^2` (general `N`), and `P_N(k) = u v + 1` with `u + v = N`!
Audit rigorously whether ANY of these landmark unconditional theorems applies (or can be adapted) to either:
  (A) forcing `a(N) > 0` for all sufficiently large `N` (Outcome B), OR
  (B) pushing `liminf #{n <= X : a(n) > 0} / X` above `25.0%` (e.g., `50%` or `100%`).
Check each theorem's **exact hypotheses** (degree, homogeneity, number of variables, uniformity in parameter `N`):
1. **Friedlander–Iwaniec (1998, Ann. of Math.):** primes of the form `x^2 + y^4` (`2` variables, total degree `4` / weighted degree `4`, positive definite). Compare with `N^2 - x^2 + 4` (indefinite, fixed `N`, **1** free variable `x`!).
2. **Heath-Brown (2001, Acta Math.):** primes of the form `x^3 + 2 y^3` (degree `3`, **2** free variables).
3. **Maynard (2020, Ann. of Math.):** primes represented by incomplete norm forms `f(x_1, ..., x_k)` (requires `>= 3` variables of degree `d`, or **degree `2`? No, Gauss/Dirichlet/Iwaniec covers `ax^2 + bxy + cy^2` in 2 variables!**).
   **WAIT A SECOND!!** `k(N - k) + 1 = -k^2 + k N + 1` IS a **2-variable quadratic polynomial** in `(k, N)`! By Iwaniec (1978, Invent. Math.) `n^2 + 1 = P_2`, and **Fouvy–Iwaniec (1997)** `p^2 + n^2` / **Friedlander–Iwaniec (1998)** `x^2 + y^4` / **Heath-Brown–Li (2017)** `a^2 + p^4` — what about **primes of the form `u v + 1` with `u + v <= X`** (we already know `~ C X`, **NOT** fixing `N`!)?
4. **Exact structural diagnosis:** Explain in one crisp paragraph the **exact** missing theorem separating A109905 from ALL 2-variable prime-representing theorems (`1`-variable uniformity: fixing `N`, `k` varies over `[1, N/2]`, with `N` NOT allowed to vary!). Label every theorem `DOES_NOT_APPLY` / `CITATION_GAP` / `OPEN`.
End with a 3-line summary.""",
    4: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, proof-driven Programme B report for Project A109905 Wave 19 Agent 4:
**Exact Cunningham/Period Structure of the `N = 2 * 3^{2t+1}` Family (Generalizing `N = 6` and `N = 54`!).**
Notice BOTH `6 = 2 * 3^1` (`t = 0`) and `54 = 2 * 3^3` (`t = 1`) lie in the exact family `N_t = 2 * 3^{2t+1}`!
Here `Q_in = {2, 3}`, `S(N_t) = {6j : 1 <= j <= (3^{2t} - 1)/2}`, `|S(N_t)| = (3^{2t} - 1)/2`, and:
  `P_{N_t}(6j) = 36 j (3^{2t} - j) + 1`,   `N_t^2 + 4 = 4 (3^{4t+2} + 1)`.
1. **Universal `5 in Q_ram` theorem (`PROVED`):** Prove `5 | 3^{4t+2} + 1` for ALL `t >= 0` (since `3^2 = 9 == -1 (mod 5)`, so `3^{4t+2} = 9^{2t+1} == (-1)^{2t+1} = -1 (mod 5)`!). Hence `5 | N_t^2 + 4` for ALL `t >= 0`, so `5 in Q_ram` ALWAYS (killing `j == ? (mod 5)`: compute the exact residue class of `j` mod `5` killed by `5`!).
2. **Exact algebraic factorization of `3^{4t+2} + 1` (Aurifeuillean? Check!):**
   `3^{4t+2} + 1 = (3^{2t+1})^2 + 1` is of the form `27^k`? No, **`3^{2(2t+1)} + 1`**: check `t = 0`: `10 = 2*5`; `t = 1`: `730 = 2*5*73`; `t = 2`: `59050 = 2*5^2*1181`! Does `3^{4t+2} + 1` admit an Aurifeuillean factorization? (No — Aurifeuillean for `b^n + 1` requires `b = 2, n == 2 (4)`, or `b = 3, n == 3 (6)`, i.e. `3^{6k+3} + 1` has `x^3 + 1` — WAIT: **`3^{4t+2} + 1 = 9^{2t+1} + 1` IS divisible by `9 + 1 = 10` for ALL `t >= 0`!!** Check `4t+2 = 2(2t+1)`: when `3 | (2t+1)`, i.e. `t == 1 (mod 3)`, `9^{2t+1} + 1` is divisible by `9^3 + 1 = 730 = 2*5*73` — **SO `73 in Q_ram` FOR ALL `t == 1 (mod 3)`!!** Check `t = 1`: `N = 54`, `73 | 2920`!).
3. **Exact `Q_ram` & `Q_out` splitting behavior mod `q in {7, 11, 13, 17, 19}`:** Using `ord_q(81)` (since `3^{4t+2} = 9 * 81^t`), determine cleanly for each `q in {7, 11, 13, 17, 19}` the exact periodic table of `((3^{4t+2} + 1)/q)` as a function of `t (mod ord_q(81))` — and prove whether `N_t = 2 * 3^{2t+1}` is blocked or remains an open infinite candidate family!
End with a 3-line summary.""",
    5: """Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write clean, complete Lean 4 code blueprints (Mathlib v4.36.0, NO `sorry`, NO `native_decide`) for:
1. `surv_card_prime_pow`: for any prime `p`, `e ≥ 1`, and `n` with `p ∣ n`, prove that the cardinality of `{k : ZMod (p ^ e) | ¬ (p : ZMod (p ^ e)) ∣ (k * (n - k) + 1)}` (or cleanly in `ℕ`: `((Finset.range (p ^ e)).filter (fun k => ¬ p ∣ (k * (n - k) + 1))).card`) equals `if p = 2 then 2 ^ (e - 1) else p ^ (e - 1) * (p - 2)`.
   (Simplify `p ∣ k * (n - k) + 1 ↔ p ∣ k ^ 2 - 1` or via `(k : ZMod p) ^ 2 = 1`! For `p = 2`: `k % 2 = 0`; for `p ≥ 3`: `k % p ≠ 1 ∧ k % p ≠ p - 1`, then lift from `range p` to `range (p ^ e)` via `k ↦ (k / p, k % p)`!)
2. `survFactor_eq_card_survivors`: using `Nat.chineseRemainder` / CRT induction over `n.primeFactors` (or `ZMod.prodEquivPi`!), prove `survFactor n = ((Finset.range n).filter (fun k => ∀ p ∈ n.primeFactors, ¬ p ∣ (k * (n - k) + 1))).card` (for `n ≥ 1`).
3. `two_mul_three_pow_odd_ram_five`: for all `t : ℕ`, prove:
   `5 ∣ (2 * 3 ^ (2 * t + 1)) ^ 2 + 4`
   and `73 ∣ (2 * 3 ^ (6 * t + 3)) ^ 2 + 4`!
   (Both are 2-line modular arithmetic proofs via `pow_succ` / `pow_mul` + `omega` or `ZMod`!)
4. `two_mul_three_pow_odd_ram_five_j`: for all `t j : ℕ` with `j ≤ 3 ^ (2 * t)`, prove:
   `5 ∣ P (2 * 3 ^ (2 * t + 1)) (6 * j) ↔ j % 5 = 3 ^ (2 * t) % 5` (Wait: verify `P_{2*3^{2t+1}}(6j) = 36 j (3^{2t} - j) + 1 == j(3^{2t} - j) + 1 == -(j - 3^{2t}/2)^2 (mod 5)` — since `2^{-1} == 3 (mod 5)`, check `t = 0: j = 3*1 = 3`; `t = 1: 3^2 = 9 == 4 (5), 3*4 = 12 == 2 (5)` — check `P_54(6*2) = P_54(12) = 12*42+1 = 505`, `5 | 505`!! **EXACT: `j % 5 = (3 * 3 ^ (2 * t)) % 5`!!**).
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
        f"A109905-W19-A{idx}",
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
        "wave": 19,
        "model": "subquadratic/subq-savant-1.4#high",
        "parallelism": 5,
        "total_elapsed_s": round(time.monotonic() - t0, 2),
        "results": res,
    }
    (W / "SUMMARY.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
