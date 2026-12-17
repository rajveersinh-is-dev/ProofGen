# Phase 12 Red-Team Audit (S5) — Phase 10/11 claims for Erdős 479

**Role:** adversarial referee. **Scope:** the claims listed in the Phase 12 request:
`research/phase11/PHASE11_SELFLOG_DESCENT.md`,
`ProofGen/Erdos479/Phase11DivisorSpectrum.lean`,
`research/phase11/PHASE11_COMPUTATIONAL_RESULTS.md`,
`research/phase11/PHASE11_AVERAGE_SUPPLY.md`,
`research/phase10/PHASE10_FINAL_REPORT.md` §16 and
`research/phase10/PHASE10_UNRESOLVED_OBLIGATIONS.md`.

**Limits of this audit.** `lake build` was not run (per the brief), so I did not
re-check the kernel proofs. For the Lean claims I checked (i) the statement in
the source against the prose claim, (ii) the stored axiom audit
(`research/phase11/computational/axiom_audit_phase11.txt`), and (iii) the
arithmetic content of every witness by exact modular exponentiation in Python.
All mathematical claims in the prose notes were re-derived by hand and, where
meaningful, checked numerically.

Re-running the probe rewrites its own results JSON; the output is deterministic
(no timestamps, no randomness), and the 50k/150k files were read-only compared
against fresh runs (identical). No repository file other than this report was
edited in content.

---

## 0. Verdict summary

| Verdict | Count |
|---|---|
| CONFIRMED | 51 |
| FALSE | 2 |
| UNSUPPORTED | 4 |
| SCOPE ERROR | 1 |
| CIRCULAR | 0 |
| **Total audited items** | **58** |

**Most serious finding:** *Bridge 2.5* in `PHASE11_AVERAGE_SUPPLY.md`
("R4PS ⇒ H2♯", labelled **Unconditional**) is an invalid inference. R4PS is a
`∀B ∃ p>B` statement; H2♯ is a `limsup` of a *proportion* `> 0`. An unbounded
witness set can have upper density 0, so R4PS gives no density conclusion.
The document itself makes exactly this objection for H1 in Remark 2.2, so the
two treatments are inconsistent. This invalidates the statement that H2♯ is
"the clean literal weakening" of R4PS.

Everything else is sound: every computational claim reproduced exactly, every
witness is a true witness, and the Lean statements match the prose.

---

## 1. `PHASE11_SELFLOG_DESCENT.md` and `Phase11DivisorSpectrum.lean`

| # | Claim | Verdict | Reason / check |
|---|---|---|---|
| A1 | `selfLog_two_mul_mem_A`: even `k`, `p>2` prime, `a>2` prime, `a<p`, `4^a≡k (p)`, `a ∣ 4^p−k` ⟹ `2pa ∈ A k` | CONFIRMED | Lean statement (`Phase11DivisorSpectrum.lean:66`) matches the doc table row exactly. Proof reduces to `reciprocalTwo_mem_A` with the correct two divisibilities. |
| A2 | `selfLog_mem_A` (base 2): `p,a` primes, `a<p`, `2^a≡k (p)`, `a ∣ 2^p−k` ⟹ `pa ∈ A k` | CONFIRMED | `:86` matches. Doc says "odd `k`" but the Lean statement has no parity hypothesis — harmless, strictly more general. |
| A3 | `prime_dvd_four_pow_sub_mem_admissibleFourPrimes`: `p ∈ P_k`, `2<q<p` prime, `q ∣ 4^p−k` ⟹ `q ∈ P_k` | CONFIRMED | `:104` matches. Mathematical content correct: `d_q ∣ q−1 < p` forces `gcd(d_q,p)=1`, then `ord_q(k)=ord_q(4^p)=d_q/gcd(d_q,p)=d_q`. |
| A4 | `SelfLogSupply` definition (∀B, self-log pair with `p>B`) | CONFIRMED | `:152` matches. |
| A5 | `selfLogSupply_implies_infinite` (even `k≠0`) | CONFIRMED | `:157` matches. Unboundedness is *explicitly assumed*, not smuggled: `2pa > 4p > 4B`. (`_hk0` is unused, which is fine.) |
| A6 | `composite_spectrum_mem_A` | CONFIRMED | `:180` matches; it feeds `two_mul_prime_mul_composite_mem_A_iff` (a genuine iff, both directions in `Phase10ReciprocalNetworks.lean:305`). |
| A7 | `mem_A_prime_mul_of_prime_dvd_two_pow_sub`: `r` prime, `r∤t`, `t∈A c`, `r ∣ 2^t−c` ⟹ `rt ∈ A(c^r)` | CONFIRMED | `:214` matches. CRT proof correct: mod `r`, `2^{rt}=(2^t)^r≡c^r`; mod `t`, `(2^t)^r≡c^r`. |
| A8 | `3634 ∈ A(-30)` | CONFIRMED | `pow(2,3634,3634)=3604=-30 mod 3634`. Also `4^23≡-30 (79)` and `23 ∣ 4^79+30`. |
| A9 | `1738 ∈ A 36` | CONFIRMED | `pow(2,1738,1738)=36`. `4^11≡36 (79)`, `11 ∣ 4^79−36`. |
| A10 | `15 ∈ A(-7)` | CONFIRMED | `pow(2,15,15)=8=-7 mod 15`. `2^3≡-7 (5)`, `3 ∣ 2^5+7`. |
| A11 | `1727 ∈ A 7` | CONFIRMED | `pow(2,1727,1727)=7`. `2^11≡7 (157)`, `11 ∣ 2^157−7`. |
| A12 | `13*1727 ∈ A(7^13)` | CONFIRMED | `pow(2,22451,22451)=13631=7^13 mod 22451`, `7^13=96889010407`. `13 ∣ 2^1727−7`, `13∤1727`. |
| A13 | "Everything in §3 is kernel-checked; every listed declaration depends only on `[propext, Classical.choice, Quot.sound]`" | CONFIRMED (stored evidence) | `axiom_audit_phase11.txt` lines 519–534 list every §3 declaration with exactly those axioms. No `sorry/axiom/native_decide/ofReduceBool/trustCompiler/Unsafe` in the module (grep). `lake build` not re-run. |
| A14 | "There are no cycles of self-log hits" | CONFIRMED | `p ↦ a_p` is strictly decreasing (`a_p < d_p ≤ p−1 < p`). |
| A15 | "Each terminal carries only finitely many hits above it (they are prime divisors of a fixed `4^q−k`)" | CONFIRMED (justification incomplete) | True, but the parenthetical only shows *finite branching*. The finiteness of the whole subtree needs König's lemma (each level is finite by induction; an infinite finitely-branching tree would contain an infinite descending path, impossible). As written the argument is a gap, the conclusion is correct. |
| A16 | "Infinitely many hits would require infinitely many terminal values" | CONFIRMED | Follows from A15. |
| A17 | §6 scope: finite computation proves nothing about infinitude; `SelfLogSupply` is a new sufficient hypothesis, not a solution | CONFIRMED | Honest and correct. |

---

## 2. `PHASE11_COMPUTATIONAL_RESULTS.md`

Command run: `python research/phase11/computational/phase11_spectrum_probe.py`
(exit 0). Summary printed: `total_hit_records: 35`, `validated_hit_records: 35`,
`failed_hit_records: 0`, `unique_k_n_witnesses: 19`, `selflog_hit_records: 14`,
`band_hit_records: 21`.

| # | Claim | Verdict | Reason / check |
|---|---|---|---|
| B1 | 35 records, 14 self-log, 21 band, 19 distinct `(k,n)`, all validated | CONFIRMED | Reproduced by re-running the probe. |
| B2 | Per-k statistics table (`p_tested`, `a_exists`, `admiss`, hits, t-distribution) | CONFIRMED | Re-run prints the identical table (e.g. `even -30 666 226 142 2 2 t=4:1 t=7:1`). |
| B3 | 35-row witness table (`n`, factorisation, `p,d,a,t,q`) | CONFIRMED | Every row re-derived from the stored JSON: `n = (2 or 1)·p·q`, `q = a+t·d`, `d = ord_p(base)`, `a = dlog`, `q` prime, and the trial-division factorisation of `n` equals the table entry (35/35, 0 mismatches). |
| B4 | "each satisfies `n ∣ 2^n − k` exactly" | CONFIRMED | All 35 stored records pass `pow(2,n,n)==k%n`; all 50k/150k records too (0 invalid). |
| B5 | Edge cases excluded: `q=p` (CRT misses `p²`) and `q=2` (2-adic part), with `k=10,p=3,q=2`: `2 ∣ 4^3−10` but `12 ∤ 2^12−10` | CONFIRMED | `(4^3−10) % 2 = 0`, `(2^12−10) % 12 = 6 ≠ 0`. Both exclusions are mathematically necessary. |
| B6 | Extended `p ≤ 50,000`: 39 records (16 self-log, 23 band), 0 failures | CONFIRMED | Fresh independent re-run: `bound 50000 ... total 39 selflog 16 band 23 unique 22 failures 0`, byte-for-byte identical hit set to `phase11_spectrum_results_50k.json`. |
| B7 | Extended `p ≤ 150,000`: 42 records (19 self-log, 23 band), 0 failures | CONFIRMED | Fresh re-run: `total 42 selflog 19 band 23 unique 25 failures 0`, identical to `phase11_spectrum_results_150k.json`. |
| B8 | New self-log hits: `1075439 ∈ A(49)`, `326329 ∈ A(-3)`, `2228071, 16888457 ∈ A(9)`, `382114303 ∈ A(11)` | CONFIRMED | Each checked: `2^a≡k (p)`, `a ∣ 2^p−k`, `p,a` prime, `a<p`, and `pow(2,n,n)==k%n`. E.g. `k=9, p=131063, a=17, n=2228071`. |
| B9 | The two `k=9` witnesses are exactly the Phase 9 ones | CONFIRMED | `research/phase9/computational/phase9_verify_suite.py:186-187` has `(9, 2228071, (17, 131063))` and `(9, 16888457, (239, 70663))` — identical `n` and prime factors. |
| B10 | Provenance table (SELFLOG §4: 16666, 1030, 19147, 262279, 3175999) | CONFIRMED (values) | 16666 appears in Phase 10 probe/seed data, 19147/262279 in Phase 8 seed/reciprocal data, 3175999 in `phase8_verify_suite.py:244` (`gap_twenty_one_second_witness`). Individual origin labels (e.g. "OEIS witness, Phase 2") were not all traced. |
| B11 | Scope section (line 152): "finite search only ... proves nothing about infinitude" | CONFIRMED | Honest; consistent with the data. |

---

## 3. `PHASE11_AVERAGE_SUPPLY.md`

| # | Claim | Verdict | Reason / check |
|---|---|---|---|
| C1 | (F1) `d_p ∣ (p−1)/2` | CONFIRMED | `4^{(p−1)/2}=2^{p−1}≡1`. Numerically checked for all odd primes `p<2000`: 0 violations. |
| C2 | (F2) `log_2 p ≤ d_p` | **FALSE** | Counterexamples: `p=5, d=2` (`2^2=4<5`); also `p=3 (d=1)`, `p=17 (d=4)`, `p=257 (d=8)`. The proved Lean theorem is `p ≤ 2^{d_p}+1` (`prime_le_two_pow_orderOf_four_add_one`), which gives only `log_2(p−1) ≤ d_p`; equality `p=2^{d_p}+1` holds exactly at Fermat-type primes. The document itself writes the correct form in §3.1 (S1). Harmless in use, but the statement must be repaired. |
| C3 | (F3) `gcd(a_p,d_p)=1` | CONFIRMED | `d_p=ord(k)=ord(4^{a_p})=d_p/gcd(a_p,d_p)`. |
| C4 | (F4) `a_p` and `d_p−a_p` escape every bound | CONFIRMED | Follows from Lemma U (`admissibleFourPrimes_discreteLog_endpoint_finite`, a formal theorem) + infinitude of `P_k`; `k≠4^a` holds on `K_remaining`. |
| C5 | (F5) `d_p=(p−1)/2` at `p=5,13,19,29` | CONFIRMED | Computed orders: 2, 6, 9, 14 = `(p−1)/2`. |
| C6 | (F6) smaller prime of a reciprocal pair is admissible; counterexample `k=14,p=5,q=101`: `1010∈A(14)`, `ord_101(14)=10 ≠ 50 = ord_101(4)` | CONFIRMED | All four facts checked: `pow(2,1010,1010)=14`, orders 10 and 50, `5 ∣ 4^101−14`, `101 ∣ 4^5−14`. |
| C7 | (F7) divisor dichotomy: `q ∣ 4^p−k`, `q≠p`, `q∤k` ⟹ `q∈P_k` or `q≡1 (p)` | CONFIRMED | `f ∣ e`, `e/gcd(e,p)=f`; `p` prime gives either `gcd(e,p)=1` (then `f=e`) or `p ∣ e ∣ q−1`. |
| C8 | Bridge 2.1: H1 + `D(X)→∞` ⇒ R4PS | CONFIRMED | Valid (monotone integer numerator: if `ν(p)>0` finitely often the numerator is bounded while `D→∞`, contradicting limsup>0). Minor defect: `log_2 N_p ≤ 2p` is false for `k<0` (e.g. `k=−30,p=23`: `N_p=70368744177694 > 2^46`). The argument only needs `ν(p)` finite / `O(p)`, so the conclusion is unaffected. |
| C9 | Bridge 2.3: H2♯ ⇒ H2 | CONFIRMED | `M≡a_p` plus `gcd(a_p,d_p)=1` gives `gcd(M,d_p)=1`, so every `r ∣ M` is a generator in `Sp_p`. |
| C10 | Bridge 2.4: H2♯ ⇒ `A(k)` infinite (even `k`) | CONFIRMED | `M≡a_p` gives `p ∣ 4^M−k`; `M ∣ 4^p−k`; `p∤M` except when `p ∣ k−4`; apply `two_mul_prime_mul_composite_mem_A_iff`. Positive density ⇒ infinitely many `p` ⇒ `2pM ≥ 6p` unbounded. |
| C11 | Bridge 2.5: R4PS ⇒ H2♯ ("Unconditional", on `P_k^natural`) | **FALSE** | R4PS is `∀B ∃p>B` (unboundedness only); H2♯ is `limsup #(witnesses ≤ X)/#(P_k ≤ X) > 0` (a density). An unbounded set of density 0 satisfies the former and not the latter (e.g. `S={p_j}` with `p_j=2^{2^j}`). R4PS gives one witness `M=q` per `p` but no count. Note the document concedes exactly this for H1 in Remark 2.2 ("the witnesses might be so sparse that their 1/d_p-weight is negligible"). Repair: restate H2♯ existentially (but then Bridge 2.3 to the density H2 breaks), or add a non-concentration hypothesis as in (NC). |
| C12 | "H2♯ is the clean literal weakening / strictly weaker as a mechanism" | UNSUPPORTED | Depends on C11. As written (density) R4PS does not imply H2♯; H2♯ does not give R4PS either (composite `M`). They are incomparable as stated, not ordered. |
| C13 | Bridge 2.6: H3 ⇒ R4PS (mod the `ω`-degeneracy caveat) | CONFIRMED | If `ν(p)=0` then `Σ_{χ≠χ0} \lvert T_p(χ)\rvert ≥ ω(p)`; H3 with `ε<1` then contradicts `RHS>0`. The alternative `ω(p)=0` for all large `p` is correctly stated as an unproved non-degeneracy input. |
| C14 | "H1 is equivalent to R4PS modulo (NC) and `D(X)→∞`" | CONFIRMED | Both directions follow as sketched (`#{ν>0} ≥ Σ_{ν>0} 1/d_p` since `d_p≥1`). Both side conditions are open. |
| C15 | §3.6 "To match `q ≡ a_p (d_p)` [with `q` primitive divisor of `Φ_e(4)`] one would need `a_p ≡ 1 (d_p)`" | SCOPE ERROR | Valid only if `d_p ∣ e`. Counterexample from the project's own data: `k=−30, p=79, d_p=39, a_p=23`; `q=179` is a primitive divisor of `Φ_89(4)` (`ord_179(4)=89`, `179=2·89+1`), and `179 ≡ 23 (39)` matches the class while `23 ≢ 1 (39)`. So the primitive-divisor route is not eliminated by this argument without an extra hypothesis tying `e` to `d_p`. |
| C16 | §3.7 "The exact obstruction" (no fixed character / Chebotarev field / complete sum encodes the joint condition) | UNSUPPORTED | This is a qualitative limitation argument, not a theorem; no formal statement or proof. Plausible, but it is an assertion about all future methods. |
| C17 | §4 item 3 `selfLog_iff`: `q ∣ 4^p−k ∧ q≡a_p (d_p)` ⟺ `q ∣ 4^p−k ∧ p ∣ 4^q−k` | CONFIRMED | Both directions: `q≡a_p` ⇒ `4^q≡4^{a_p}≡k (p)`; conversely `p ∣ 4^q−k` ⇒ `q≡a_p (d_p)` since `d_p=ord_p(4)`. `p∤k` is automatic from `q ∣ 4^p−k` (else `p∣4`). |
| C18 | §4 item 5 character orthogonality and `ν(p)=0 ⇒ Σ_{χ≠χ0} \lvert T_p(χ)\rvert ≥ ω(p)` | CONFIRMED | Standard, and `T_p(χ0)=ω(p)` by definition of the `χ(q)=0` convention. |
| C19 | §4 item 8: Lemma U extends to `P_k^natural` | CONFIRMED (sketch) | The endpoint-finiteness proof uses only `p` prime and the existence of `a<d_p` with `4^a≡k`; both hold on `P_k^natural`. |
| C20 | §2.4 table: H2 alone implies nothing ("---") | CONFIRMED | Correct: `a_p∈Sg_p` does not produce an integer `M ∣ N_p` with `M≡a_p`, so no `A(k)` element follows. (The answer to the brief's question "is H2 ⇒ A(k) infinite correct?" is: it is not claimed, and correctly so; only H2♯ gives it.) |
| C21 | Bridge 2.4 statement "H2♯ ⇒ A(k) infinite" | CONFIRMED | See C10. |
| C22 | `k=10, p=13, M=641·17449 ≡ 5 (6)` hits the class but fails sharpness at 17449; `2pM ∉ A(10)` | CONFIRMED | `M=11184809 ≡ 5 (6)`, `M ∣ 4^13−10`, `ord_17449(4)=4362 ∤ 13(M−1)`, `pow(2,2·13·M,2·13·M) ≠ 10`. |
| C23 | `k=2`: `215326=2·23·4681 ∈ A(2)`, `4681=31·151`, prime divisors of `4^23−2` are `2,7,31,73,151,631,23311`, none `≡6=a_23 (11)` | CONFIRMED | `pow(2,215326,215326)=2`; factorisation and residues verified; `4^6≡2 (23)`. |
| C24 | §3.1 (S1) `d_p ≥ log_2(p−1)` | CONFIRMED | Follows from `p ≤ 2^{d_p}+1`; this is the correct form (see C2). |

---

## 4. `PHASE10_FINAL_REPORT.md` §16 and `PHASE10_UNRESOLVED_OBLIGATIONS.md`

**Section 16 of the final report makes no barrier claim**: it is the
"Single Strongest Next Research Direction" and is explicitly a heuristic
(`d_p ≈ log_2 p` for near-Fermat primes, averaging, multi-prime compensation).
The barrier assertions are in §7 of the same report and in §2 of the
obligations document.

| # | Claim | Verdict | Reason / check |
|---|---|---|---|
| D1 | §2.1 "Analytic & sieve barriers ... Confirmed": Brun/Selberg, Large Sieve, Pólya–Vinogradov/Burgess/Weil, Bombieri–Vinogradov, Chebotarev cannot control `q ∣ 4^p−k_0` in the class `a_p (d_p)` | UNSUPPORTED (argued, not proved) | These are prose arguments in research notes (`w1b_progA_analytic_nt.md`, `PHASE10_PRIME_SUPPLY_ATTACKS.md`). No theorem of the repo formalizes "method X cannot prove Y". The reasoning is plausible, but "Confirmed"/"proved" is an overstatement: the only machine-checked barrier in this family is Lemma U. |
| D2 | §2.2 Cyclotomic & Aurifeuillean barrier via Lemma U (`{p∈P_k : min(a_p,d_p−a_p) ≤ A}` finite) | CONFIRMED (formal core) | `admissibleFourPrimes_discreteLog_endpoint_finite` is a real theorem (`Phase10StructuralAndObstructions.lean:207`; axiom-audited). Proof re-read: case `a≤A` gives `p ∣ 4^a−k ≠ 0`; case `d_p−a≤A` gives `p ∣ 4^b·k−1 ≠ 0`. |
| D3 | "eliminating ... fixed-field Chebotarev routes" | UNSUPPORTED | Lemma U only eliminates routes that force `a_p ≡ ±1` or bounded `min(a_p,d_p−a_p)`; saying it eliminates *all* fixed-field Chebotarev routes is an interpretation, not a theorem. |
| D4 | §2.3 Composite-partner & network barriers (Theorem C: `ord_{r^e}(4) ∣ p(M−1)`; directed cycles need neutral rest-products) | CONFIRMED (formal theorems) | `two_mul_prime_mul_composite_mem_A_iff`, `squarefree_anchored_network_mem_A_iff`, `neutral_rest_cycle_mem_A_iff` exist and are axiom-audited. The elaborations ("without removing the growing-modulus divisor problem") are argued. |
| D5 | §2.4 Prime-power `e>1`: `M=1,p=3,e=2,k=5 → 9 ∉ A(5)` | CONFIRMED | `2^9−5=507=3·13^2`, and `9 ∤ 507`. |
| D6 | §1.1 "`(A k_0).Infinite` (equivalently `∀B ∃ n∈A k_0, B < outsideOrderIndex n`)" | CONFIRMED (formal) | `infinite_A_iff_unbounded_outsideOrderIndex` (`Phase6LiftingDichotomy.lean:342`), for `k∉{−1,0,1}`; axiom-audited. |

All barriers in D1/D3 are **argued, not proved**. That is expected (limitative
statements about methods are not theorems), but the word "Confirmed" in the
obligations document overstates the status.

---

## 5. Independent checks performed (commands and output)

All checks are standard-library Python 3.15.2.

**(1) Probe reproduction**
```
> python research/phase11/computational/phase11_spectrum_probe.py
Summary:
  total_hit_records: 35
  validated_hit_records: 35
  failed_hit_records: 0
  unique_k_n_witnesses: 19
  selflog_hit_records: 14
  band_hit_records: 21
```

**(2) Witness / structural facts** (`rt_check1.py`, key lines)
```python
def check_A(n,k): return pow(2,n,n)==k%n
check_A(3634,-30); check_A(1738,36); check_A(15,-7); check_A(1727,7); check_A(13*1727,7**13)
# 3634 -> pow=3604 = -30%3634 OK ; 1738 -> 36 OK ; 15 -> 8 = -7%15 OK ;
# 1727 -> 7 OK ; 22451 -> 13631 = 7^13 % 22451 OK
print(pow(4,23,79), -30%79)        # 49 49
print(pow(4,79,23)==(-30)%23)      # True
print(pow(4,79,11)==36%11)         # True
print(pow(2,157,11)==7%11)         # True
```
Output excerpt:
```
F1: violations of d_p | (p-1)/2: [] count 0
F2: p > 2^d + 1 violations: []
    p > 2^d violations (i.e. log2 p > d): [3, 5, 17, 257]
F6: 1010 in A(14)? True ; ord_101(14)=10 ord_101(4)=50 ; 5|4^101-14 True ; 101|4^5-14 True
```

**(3) Stored JSON integrity** (`rt_check2.py`)
```
phase11_spectrum_results.json      bound=5000   total=35 selflog=14 band=21 unique=19 invalid=0
phase11_spectrum_results_50k.json   bound=50000  total=39 selflog=16 band=23 unique=22 invalid=0
phase11_spectrum_results_150k.json  bound=150000 total=42 selflog=19 band=23 unique=25 invalid=0
(bad selflog records: none ; bad band records: none)
```

**(4) Completeness re-run at the extended bounds** (`rt_rerun.py`)
```
> python rt_rerun.py 50000
bound 50000 elapsed 3.3 s ; total 39 selflog 16 band 23 unique 22 failures 0
fresh run identical to stored JSON: True
> python rt_rerun.py 150000
bound 150000 elapsed 12.1 s ; total 42 selflog 19 band 23 unique 25 failures 0
fresh run identical to stored JSON: True
```

**(5) Factorisation column** (`rt_factor.py`): 35 rows checked, 0 mismatches
(`n = (2 if k even else 1)·p·q`, no other prime factors).

**(6) Sharpness counterexample** (`k=10,p=13,M=641·17449`)
```
M= 11184809  M mod 6= 5
M | 4^13-10? True
ord_17449(4)= 4362  ord_641(4)= 32
4362 | 13*(M-1)? False
2*13*M in A(10)? False
```

**(7) The `q=2` edge case:** `(2**12 - 10) % 12 = 6` while `(4**3 - 10) % 2 = 0`.

**(8) The `H1` log bound:** `4**23 + 30 = 70368744177694 > 2**46`.

---

## 6. Claims that must be withdrawn or repaired

1. **`PHASE11_AVERAGE_SUPPLY.md`, Bridge 2.5 (R4PS ⇒ H2♯) — withdraw the word
   "Unconditional" and the implication.** R4PS gives unboundedness only;
   H2♯ is a positive-upper-density statement. Repair: either restate H2♯ as
   `∀B ∃ p>B` (but then Bridge 2.3 to the density H2 must be re-proved
   separately), or add a non-concentration hypothesis analogous to (NC) in
   Remark 2.2, e.g. `limsup_X #{p≤X : p carries an R4PS witness}/#(P_k∩[1,X]) > 0`.
2. **`PHASE11_AVERAGE_SUPPLY.md`, §2.4 and §6: "H2♯ is the clean literal weakening
   of R4PS".** Downgrade: as currently defined, H2♯ is *incomparable* with
   R4PS (R4PS ⇒ H2♯ is the false step above; H2♯ ⇏ R4PS because `M` may be
   composite). It is still a sufficient condition for `A(k)` infinite.
3. **`PHASE11_AVERAGE_SUPPLY.md`, (F2): `log_2 p ≤ d_p` is false** (`p=5`,
   `d_p=2`; also `p=3,17,257`). Replace by `log_2(p−1) ≤ d_p`
   (equivalently `p ≤ 2^{d_p}+1`), which is what is proved and used.
4. **`PHASE11_AVERAGE_SUPPLY.md`, §3.6: the inference "`q ≡ a_p (d_p)` for a
   primitive divisor of `Φ_e(4)` needs `a_p ≡ 1 (d_p)`" needs the missing
   hypothesis `d_p ∣ e`.** Counterexample: `k=−30, p=79, a_p=23, d_p=39,
   q=179` primitive for `e=89`, `179 ≡ 23 (39)`.
5. **`PHASE11_AVERAGE_SUPPLY.md`, Bridge 2.1: replace `log_2 N_p ≤ 2p` by
   `ν(p) ≤ log_2 N_p ≤ 2p + log_2(1+|k|/4^p)`** (or simply note `ν(p) ≤ 2p+O(1)`),
   which is false as written for `k<0`.
6. **`PHASE11_SELFLOG_DESCENT.md` §5: the descent-forest justification is
   incomplete.** Add the König's-lemma step (finite branching + finite levels ⇒
   an infinite tree would have an infinite descending path) before concluding
   that a terminal supports finitely many hits.
7. **`PHASE10_UNRESOLVED_OBLIGATIONS.md` §2.1/§2.3: "Exact Barriers Confirmed
   in Phase 10" overstates the status of the analytic/sieve/Chebotarev
   barriers.** They are arguments in research notes, not proved theorems; only
   Lemma U (and the formal network/composite theorems) are machine-checked.
   Recommend labelling them "argued" rather than "confirmed".

Nothing in the audit warranted a CIRCULAR verdict: no audited hypothesis
assumes `(A k).Infinite` or `ReciprocalFourPrimeSupply`.

---

## 7. Overall assessment

- **Solid:** the Phase 11 Lean layer (`Phase11DivisorSpectrum.lean`) states
  exactly what the prose says, has no forbidden markers, and every declaration
  is axiom-audited to the standard three axioms. All witnesses are true
  witnesses (verified independently). The computational probe is honest,
  deterministic and fully reproducible, including at the extended bounds.
- **Fragile:** the average-supply note's bridge from R4PS to the divisor-spectrum
  hypothesis (Bridge 2.5) is the one real logical error; the rest of that note
  is either elementary and correct or explicitly labelled open/heuristic.
- **Unchanged:** Erdős 479 remains open; nothing audited here claims to solve it,
  and no `k ∈ K_remaining` gets an unconditional `(A k).Infinite`.
