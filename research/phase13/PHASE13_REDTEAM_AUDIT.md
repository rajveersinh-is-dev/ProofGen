# Phase 13 Red-Team Audit (S5) — adversarial referee

**Date:** 2026-12-08
**Role:** S5, red-team referee. **Deliverable:** this file only. No Lean edits, no `lake build`.
**Limits of this audit.** I did not run `lake build` (forbidden by the brief), so build-level
claims are marked UNVERIFIED; I did inspect the stored axiom audit and re-ran the Python
verification suite. Web search was unavailable, so no literature check was made. All
arithmetic below was re-derived by hand and checked with the repository's Python 3.15.2
(scripts in the session temp directory, nothing written into the repo except this file).

**Snapshot.** Files present under `research/phase13/` when audited (14:56 local):
`PHASE13_BASELINE_AUDIT.md`, `PHASE13_NOVELTY_AUDIT.md`, `PHASE13_RECURSION_LEDGER.md`,
`PHASE13_UNRESOLVED_OBLIGATIONS.md`, `PHASE13_VERIFICATION_REPORT.md`,
`PHASE13_FACTORIZED_TARGETS.md` (appeared at 14:51, revised 14:56),
`computational/axiom_audit_phase13.txt`, `computational/phase13_verify_suite.py`,
`computational/phase13_signed_pairs.py`.
**Absent at snapshot** although referenced by present documents: `PHASE13_SIGNED_PAIRS.md`,
`PHASE13_NORM_FORMS.md`, `PHASE13_MECHANISM_AUDIT.md`, `PHASE13_FINAL_REPORT.md`; there is
also **no JSON** computational result under `research/phase13/computational/`. The set was
being written concurrently, so this is a snapshot verdict; later files are outside it.

---

## 1. AUDIT 1 — the G0 repairs

| # | Item (requested repair) | Verdict | Evidence and reason |
|---|---|---|---|
| A1 | F2 lower bound is `log_2(p−1) ≤ d_p` | **CONFIRMED-FIXED** | `PHASE11_AVERAGE_SUPPLY.md:28` now reads `log_2 (p-1) ≤ d_p ≤ (p-1)/2`, derived from `p ≤ 2^{d_p}+1`. Numerically, for the 2261 odd primes `< 20000`, 0 violations of `p ≤ 2^d+1`; equality holds exactly at `p = 3,5,17,257`. |
| A2 | F2 explicitly retracts the false form `log_2 p ≤ d_p` | **CONFIRMED-FIXED** | `PHASE11_AVERAGE_SUPPLY.md:28`: "The stronger form … is FALSE (e.g. p=5 …; likewise p=3,17,257); it was withdrawn after the Phase 12 red-team audit." Re-check: `p ≤ 2^d` fails exactly at `p = 3,5,17,257` below 20000. |
| A3 | Bridge 2.5 is withdrawn/qualified (`R4PS ⇏ H2♯`) | **CONFIRMED-FIXED** | `PHASE11_AVERAGE_SUPPLY.md:106`: "**WITHDRAWN AS STATED.** The Phase 12 red team is right: R4PS is an unboundedness statement … while H2♯ is a positive-density limsup … no density conclusion follows." The replacement `H2♯_∞` (`∀B ∃ p>B` sharp `M`) is correct: R4PS ⇒ `H2♯_∞` with `M=q` (a prime `q>p` is sharp because `ord_q(4) | q−1 | p(q−1)`), and `H2♯_∞` ⇒ `A(k)` infinite because witnesses at `p > B > max` prime divisor of `|k−4|` are coprime to `p` (see the correction in §2, B13). |
| A4 | §2.4 table no longer says H2♯ is implied by R4PS | **NOT FIXED** | `PHASE11_AVERAGE_SUPPLY.md:135` still has the row `| H2♯ | H2, and A(k) infinite | R4PS on P_k^natural | open |`. This directly contradicts line 106 of the same file. |
| A5 | §2.4 text and §6 no longer call H2♯ the "clean literal weakening" | **NOT FIXED** | `PHASE11_AVERAGE_SUPPLY.md:138`: "H2♯ is the clean literal weakening (R4PS ⇒ H2♯ ⇒ infinitude)"; `:202`: "H2♯ is the cleanest literal weakening of the prime-supply target." Both repeat the withdrawn implication. The Phase 12 red-team item 2 was explicitly about §2.4 and §6. |
| A6 | §3.6 carries the hypothesis `d_p | e` | **CONFIRMED-FIXED** | `PHASE11_AVERAGE_SUPPLY.md:160`: "**If in addition `d_p | e`**, then matching `q ≡ a_p (d_p)` would force `a_p ≡ 1 (d_p)` … The hypothesis `d_p | e` is essential: without it the inference is invalid". The recorded counterexample re-verified: `ord_79(4)=39`, `4^23 ≡ −30 ≡ 49 (79)`, `ord_179(4)=89`, `179 ≡ 23 (39)`, `179 = 2·89+1`. |
| A7 | Phase 10 supply-attack note has a scope note: barriers are prose | **CONFIRMED-FIXED** | `PHASE10_PRIME_SUPPLY_ATTACKS.md:3–8`: "**Scope note (added in Phase 13, G0 repair).** The barrier discussions … are *mathematical arguments written in prose*, not machine-checked theorems. Only the results that have Lean declarations … are kernel-verified." |
| A8 | The same finding also covered `PHASE10_UNRESOLVED_OBLIGATIONS.md` §2 | **NOT FIXED** | That file still has the heading "## 2. Exact Barriers Confirmed in Phase 10" (line 12) and item 1 calls the sieve/Chebotarev barriers "fail" (line 14). The Phase 12 red-team item 7 named this file; the Phase 13 scope note is only in a different file. |
| A9 | Minor: Bridge 2.1 `log_2 N_p ≤ 2p` corrected | **CONFIRMED-FIXED** | `PHASE11_AVERAGE_SUPPLY.md:80` now has `ν(p) ≤ log_2 N_p ≤ 2p + log_2(1+|k|)`. The defect is real: `4^23+30 > 2^46`. |
| A10 | Minor: descent-forest König's-lemma gap | **NOT FIXED (documented)** | `PHASE11_SELFLOG_DESCENT.md` is unchanged; the gap is recorded in `PHASE13_UNRESOLVED_OBLIGATIONS.md:27–29` and `PHASE13_RECURSION_LEDGER.md:99–100` as outside the authorised file set. Honest, but still open. |

**Audit 1 counts: 6 CONFIRMED-FIXED, 4 NOT FIXED.**

The H2♯ residue (A4/A5) is the one that matters: the *bridge paragraph* was repaired, but the
false implication survives in the same note's table and in both summary sentences, and the
Phase 13 baseline audit certifies the repair as "DONE" (see B5).

---

## 2. AUDIT 2 — the Phase 13 claim set on disk

| # | File / claim | Verdict | Reason / evidence |
|---|---|---|---|
| B1 | Baseline: branch `erdos-479-phase9`, HEAD `1b954d1`, Phases 10–12 uncommitted | **CONFIRMED** | `git log` HEAD is `1b954d1`; `git status` shows `research/phase10–12` untracked (Phase 13 is of course also uncommitted). |
| B2 | Baseline: `lake build` 8258 → 8260 jobs, exit 0 | **UNVERIFIED** | Not run by me (brief forbids). The 8258 pre-figure matches the Phase 12 report; the 8260 post-figure is self-reported. |
| B3 | Baseline: axiom audit 391 → 393 declarations, 0 non-standard | **CONFIRMED** | Parsed `axiom_audit_phase13.txt`: 393 entries, 393 unique names, 0 entries with any axiom outside `{propext, Classical.choice, Quot.sound}`. The pre-count 391 is the Phase 12 report's figure. |
| B4 | Baseline: `git diff Statement.lean` = 0 bytes; forbidden markers 0 | **CONFIRMED** | `git diff -- ProofGen/Erdos479/Statement.lean` is empty. Scan of `ProofGen/Erdos479/*.lean` for `sorry/admit/Admitted/oops/native_decide/ofReduceBool/trustCompiler/believe_me` (and `axiom/unsafe/opaque` declarations): 0 hits. Scope caveat: the rest of this multi-problem repo contains thousands of `sorry`s in unrelated problem files; the claim is only true for the Erdős 479 subtree. |
| B5 | Baseline: G0 repair (a) marked **DONE** | **NEW ERROR** | Contradicted by A4/A5: the withdrawn `R4PS ⇒ H2♯` implication is still asserted at `PHASE11_AVERAGE_SUPPLY.md:135,138,202`. The table entry "DONE" overstates the state of the file. |
| B6 | Baseline: G0 repairs (b), (c) and the Bridge 2.1 minor marked DONE | **CONFIRMED** | A1/A2, A6, A9. |
| B7 | Baseline: G0 repair (d) marked DONE (scope note) | **CONFIRMED** | The scope note exists (A7). Residual: the original finding also covered another Phase 10 file (A8). |
| B8 | Novelty: the two Lean results are class 3 and class 6, not breakthroughs | **CONFIRMED** | Fair classification. `compositeSharp_of_squarefree_carmichael` is an elementary Korselt-type condition; `carmichael_divisor_mem_A` is a conditional reduction through `composite_spectrum_mem_A`. Neither assumes or proves the target. |
| B9 | Novelty: rows for S1–S5 programme outputs | **UNSUPPORTED** | At snapshot only S1 exists (`PHASE13_FACTORIZED_TARGETS.md`); `PHASE13_SIGNED_PAIRS.md`, `PHASE13_NORM_FORMS.md`, `PHASE13_MECHANISM_AUDIT.md` are absent, so their assessments cannot be checked. The S5 row is a category error: `PHASE13_REDTEAM_AUDIT.md` is an audit, not a "refuted claim" (taxonomy 8). |
| B10 | Ledger R1: `A(6)∞ ⇒ A(36)∞` is kernel-checked with `m = 2` | **CONFIRMED** | `even_base_unified_power_transfer_infinite` exists (`SubclassClassification.lean:1243`); for `c=6, m=2` its hypotheses hold (`oddPart 2 = 1`, Euler condition vacuous), and `solutionSet 6` is converted to `A 6` internally. |
| B11 | Ledger R1: "`k = 36` is exactly as hard as the open seed `k = 6`" | **UNSUPPORTED** | Only `A(6)∞ ⇒ A(36)∞` is proved. The converse is not, so "exactly as hard" (equal difficulty) is not established; `A(36)` might be easier. |
| B12 | Ledger R2: parity obstruction, "only `p=5`", `7 ∈ A(9)` | **CONFIRMED** | `2^7 − 9 = 119 = 7·17`; `4 − 9 = −5`; `2^5 − 9 = 23` is odd. See AUDIT 3 (C3/C4) for the numerical re-check. |
| B13 | Ledger R3: "`p | M` and `M | 4^p − k` would give `p | k`, impossible for `p ∈ P_k`" | **NEW ERROR** | By Fermat, for odd `p`, `4^p ≡ 4 (mod p)`, so `p | M` and `M | 4^p − k` give `k ≡ 4 (mod p)`, i.e. `p | k − 4`, **not** `p | k`. And `p ∈ P_k` with `p | k−4` is possible: `k=14, p=5`, `14 ≡ 4 (mod 5)` and `ord_5(14)=ord_5(4)=2`. The correct statement is that only finitely many `p` divide `k−4`; the theorem itself assumes `Nat.Coprime p M`, so the Lean result is unaffected, but the ledger's justification is wrong. |
| B14 | Ledger R4: "Lemma U kills fixed-modulus conclusions" | **UNSUPPORTED** | Lemma U only bounds `min(a_p, d_p−a_p)`; it says nothing about `a_p` modulo a fixed divisor of `d_p`. Counterexample to the claim as a general assertion: `k=6, p=211`, `d_p=105`, `a_p=22` (so `a_p ≡ 1 mod 3`, `3 | d_p`, `min(a_p,d_p−a_p)=22`). The no-supply conclusion still stands on objection 3 (a character constraint does not produce a divisor in the class). |
| B15 | Ledger fixpoint counts: `Phase12SupplyEquivalence.lean` 5 theorems + 1 def; `Phase13FactorizedTarget.lean` 2 theorems | **CONFIRMED** | 5 `theorem`s and `SelfLogSupplyOdd` in the Phase 12 file; 2 `theorem`s in the Phase 13 file. |
| B16 | Unresolved obligations items 1–5 | **CONFIRMED** | Consistent with the Phase 12/13 documents; no item assumes the target. |
| B17 | Unresolved obligations item 6: "Bateman–Horn insufficient, GRH + Artin no help" | **UNSUPPORTED** | These are prose conclusions inherited from Phase 12 S4; no proof or formal statement is present here. |
| B18 | Unresolved obligations §3 "Recorded defects not repaired" | **NEW ERROR (omission)** | It omits the still-live H2♯ assertions (A4/A5) and the "Exact Barriers Confirmed" heading (A8), although the baseline audit certifies the G0 repairs as done. |
| B19 | Verification §2: axiom / trust-base audit | **CONFIRMED** | Stored artifact: 393 unique declarations, all on `[propext, Classical.choice, Quot.sound]`; includes `compositeSharp_of_squarefree_carmichael` and `carmichael_divisor_mem_A`. No `sorryAx`, `ofReduceBool`, `trustCompiler`. |
| B20 | Verification §3: statement integrity and forbidden markers | **CONFIRMED** | Same checks as B4. |
| B21 | Verification §4: `phase13_verify_suite.py` exit 0, PASS | **CONFIRMED (vacuous for Phase 13)** | Re-ran it: `phase12 suite: total witnesses checked: 191 | failures: 0 | PASS (exit 0)`; then `phase13 witness records checked: 0`, `failures: 0`, `PASS`. The Phase 12 half is real; the Phase 13 half checks nothing because no JSON exists. |
| B22 | Verification §4: the suite "scans every JSON under `research/phase13/computational/`" | **NEW ERROR** | The code uses `COMP13.glob("*.json")` (line 53), which is not recursive; files in subdirectories are invisible. With zero JSON files the claim is also vacuous. The `walk` function itself is sound for dicts carrying integer `k` and `n`. |
| B23 | Verification §4/§5 references to `PHASE13_SIGNED_PAIRS.md` and `PHASE13_FINAL_REPORT.md` | **UNSUPPORTED** | Both files are absent at snapshot; the referenced commands/exit codes cannot be checked. |
| B24 | S1 spot checks: `943 ∈ A(49)`, `39 ∈ A(125)`, `1738 ∈ A(36)`, `869 ∉ A(6)`, `869 ∉ A(−6)`, `1075439 ∈ A(49)` | **CONFIRMED** | `pow(2,n,n)==k%n` returns True/False exactly as claimed; `1075439 = 97·11087` with `2^97 ≡ 49 (11087)` (self-log with `p=11087`, `a=97 < p`). |
| B25 | S1 §3.2: "every self-log hit has `p ≡ 1` or `7 (mod 8)`" | **CONFIRMED** | This is exactly what Lemma 2.9 gives: `p ≡ 3,5 (mod 8)` forces `a_p` even, hence (for prime `a_p > 2`) a contradiction. The earlier 14:52 revision said "`p ≡ 7` only", which Lemma 2.9 does not prove; the 14:56 revision is correct. |
| B26 | S1 §3/§5 `[COMPUTED]` counts (hits `< 2·10^5`, rankings) and `phase13_signed_pairs.py` outputs | **UNSUPPORTED** | No stored JSON/result exists at snapshot, so the counts cannot be reproduced from disk. The signed-pair script's definition is a correct sufficient condition (`q | 2^p − s c` and `p | 2^q − t c` ⇒ `pq | 2^{pq} − c²`), but no run output is stored. Several individual witnesses were spot-checked and passed (B24). |

**Audit 2 counts: 15 CONFIRMED, 6 UNSUPPORTED, 4 NEW ERROR, 1 UNVERIFIED.**

No audited Phase 13 claim assumes `(A k).Infinite` or the master supply, so
**0 CIRCULAR**. Both directions of the `iff`s in S1 that lie on this audit's path
(`PHASE13_FACTORIZED_TARGETS.md` Thm 1.1, 1.3, 1.4, 1.6, Cor 1.7, Prop 2.3, Thm 4.2) were
re-derived by hand and hold; one caveat: Cor 1.7 needs `c^m ≠ 2` (otherwise `|c^m − 2| = 0`
and every prime divides it), which is automatic on `K_remaining` but not stated. The
parity/2-adic claims were checked separately in AUDIT 3.

---

## 3. AUDIT 3 — independent re-checks

### 3.1 `prime_dvd_four_pow_sub_dichotomy` (`Phase12SupplyEquivalence.lean:161–189`)

**Statement** (`:161–164`): `q` prime, `q ≠ 2`, `q ≠ p`, `q ∤ k`, `q | 4^p − k` implies
`q ∈ admissibleFourPrimes k ∨ p | q − 1`.

**Verdict: CONFIRMED.** The proof is sound. With `e = ord_q(4)`, `f = ord_q(k)`:
`4^p ≡ k` gives `f | e` and `e/gcd(e,p) = f` (`orderOf_pow'`). Since `p` is prime,
`gcd(e,p) ∈ {1,p}`. If `gcd = 1` then `f = e`, and the remaining fields of
`admissibleFourPrimes` are supplied (`q` prime, `q > 2`, `q ∤ k`). If `gcd = p` then
`p | e`, and `e | q−1` by Fermat, so `p | q−1`. Edge cases: `p = 2` makes the second
disjunct true for every odd `q`; `q = p` and `q = 2` are excluded hypotheses; `q ∤ k` is
needed only for the admissible branch.

**Counterexample search** (`p,q ≤ 2000` primes, `q ≠ p`, `q ≠ 2`, `q | 4^p − k`, `q ∤ k`):

```text
$ python s5_dichotomy_search.py
[class-level, all k] pairs checked: 90902, violations: 0
[explicit k in [-1000,10000]] triples with q | 4^p-k, q!=p, q!|k: 5935304, violations: 0
first violations: []
pairs where p | q-1 and gcd(e,p)>1 (the forced case): 473
```

The class-level check is exhaustive over **all** integers `k` (the property depends only on
`k mod q`); the explicit enumeration covers 5,935,304 triples. Zero counterexamples, as the
proof predicts. The only way to avoid the admissible branch is `p | e`, which forces
`p | q−1`.

### 3.2 The `k = 9` parity claim

**Lemma 2.9** (`PHASE12_SQUARE_POWER.md:131–134`): for `p` odd, `c² ∈ ⟨2⟩ mod p`,
`a_p = log_2(c²)`, `0 ≤ a_p < d_p`, if `p ≡ 3,5 (mod 8)` and `a_p` is odd then `2^{a_p}` is a
non-residue while `c²` is a residue.

**Verdict: CONFIRMED.** `(2/p) = −1` for `p ≡ 3,5 (mod 8)`, and
`2^{a_p} = 2·(2^{(a_p−1)/2})²` has Legendre symbol `−1` for odd `a_p`; `c²` is a square
(`p | c` is impossible because then `2^{a_p} ≡ 0`). Hence `a_p` is even.

**Corollary 2.10** (`:136–137`): a self-log hit has `a_p = 2`, hence `p | 4 − c²`.

**Verdict: CONFIRMED under the project's self-log definition**, which requires `a_p` prime
(`phase11_spectrum_probe.py:222`: `a > 2 and is_prime(a) and …`). An even prime is 2.
Wording defect: the corollary does not repeat "prime"; without it the step fails.

**Numerical check** (c = 3, 5, 7; p ≤ 5000; p ≡ 3,5 mod 8; c² ∈ ⟨2⟩):

```text
c=3: checked=270 odd_a=[] even_a>2_hits=[] prime_hits=[] a=2_cases=[(5, True)]
c=5: checked=273 odd_a=[] even_a>2_hits=[] prime_hits=[] a=2_cases=[]
c=7: checked=272 odd_a=[] even_a>2_hits=[] prime_hits=[] a=2_cases=[(5, True)]
```

Extending to all odd `c ≤ 21`, `p ≤ 5000`: 2707 primes checked, 0 odd `a_p`, 0 even `a_p > 2`
with `a_p | 2^p − c²`, 0 prime-`a_p` hits. So no counterexample to the corollary exists in
range; the `a=2` cases (`p=5` for `c=3,7`) satisfy `p | 4 − c²` automatically.

**The `k=9` instance:** `4 − 9 = −5`, so the only `p ≡ 3,5 (mod 8)` with `a_p = 2` is
`p = 5`; `2^5 − 9 = 23` is odd, so `2 ∤ 23` and there is no hit. Both known witnesses have
`p ≡ 7 (mod 8)`: `131063 = 2^17 − 9` and `70663` (`a_p = 239`).

---

## 4. Verdict summary and most serious finding

| Verdict | Audit 1 | Audit 2 | Audit 3 | Total |
|---|---|---|---|---|
| CONFIRMED | 0 | 15 | 5 | **20** |
| CONFIRMED-FIXED | 6 | 0 | 0 | **6** |
| NOT FIXED | 4 | 0 | 0 | **4** |
| NEW ERROR | 0 | 4 | 0 | **4** |
| UNSUPPORTED | 0 | 6 | 0 | **6** |
| UNVERIFIED | 0 | 1 | 0 | **1** |
| **Total audited items** | **10** | **26** | **5** | **41** |

**Most serious finding.** The G0 repair of the `R4PS ⇒ H2♯` error is incomplete while being
reported as complete. `PHASE11_AVERAGE_SUPPLY.md:106` correctly withdraws the implication,
but the same file still asserts it at `:135` (table row "implied by R4PS on P_k^natural"),
`:138` ("H2♯ is the clean literal weakening (R4PS ⇒ H2♯ ⇒ infinitude)") and `:202`
("cleanest literal weakening"), and `PHASE13_BASELINE_AUDIT.md:20` marks the repair "DONE".
The Phase 12 red team had already shown the implication is false (unboundedness does not
give positive density), so this is a known-false claim still presented as a weakening, not a
new speculation. It is a documentation/logic defect, not a Lean soundness issue: no Lean
declaration depends on it.

**Second most serious.** The Phase 13 computational verification is vacuous for Phase 13:
`phase13_verify_suite.py` reports `phase13 witness records checked: 0` (no JSON exists), its
file discovery is non-recursive contrary to the verification report's wording, and the report
cites programme reports (`PHASE13_SIGNED_PAIRS.md`, `PHASE13_FINAL_REPORT.md`, S3/S4) that are
absent at snapshot. The Phase 12 half of the suite is real and passes (191 witnesses).

**What held up.** The two Phase 13 Lean theorems are correctly stated and conditional on the
master supply, axiom-audited to the standard three axioms; `prime_dvd_four_pow_sub_dichotomy`
is correct with 0 counterexamples in 5,935,304 searched triples; and the `k = 9` parity
lemma and corollary are correct under the project's prime-`a_p` self-log definition, with 0
violations in 2707 checks. Erdős 479 remains open and nothing audited here claims otherwise.
