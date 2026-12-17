Refereeing Cycle 3 Phase 10 — inspecting all 18 theorems, Wave 2 repairs, and the axiom audit against the Lean sources.
Sources read: 9 public theorems in ReciprocalNetworks, 9 in StructuralAndObstructions. Now checking the count, hidden hypotheses, and prior referee template.
All Wave 2 repairs locate correctly in source, and the audit shows no `sorryAx`. Running a full `lake build` now for independent sign-off per project rules.
Independent check: audit parses to 367 entries with unique tokens exactly `{propext, Classical.choice, Quot.sound}`, and all Phase 10 names present. Writing the verdict file, then returning it.
# Final Formalization & Integrity Referee Verdict — Erdős 479, Phase 10 (Cycle 3, Programme F)

Saved to `research/phase10/agent_outputs/wave3/w3_final_referee.md`.

## 1. Precise research question

**VERDICT: PASS** (formalization & integrity), with one metadata correction: the prompt/manifest says "18 new Phase 10 public theorems", but the sources contain **19** public `theorem` declarations (10 in `Phase10ReciprocalNetworks.lean`, 9 in `Phase10StructuralAndObstructions.lean`), and all 19 appear in the axiom audit. I audited all 19; none is vacuous, circular, or a weakening of Erdős 479. No Phase 10 theorem claims the full `Erdos479Statement`; supply-based infinitude theorems remain explicitly conditional on their stated supply hypotheses — legitimate, not circular.

## 2. Definitions and assumptions used

Base (`Statement.lean`): `A k = {n | 0<n ∧ (n:ℤ)∣2^n−k}` (ll.34–35); `solutionSet k` (ll.30–31); `Erdos479Statement := ∀ᵉ(k)(k≠1), (solutionSet k).Infinite` (ll.42–43) with `Erdos479Canonical`/`erdos479Statement_iff` (ll.46–50), `solutionSet_eq_A` for `k≠1` (l.61) — literal upstream statement, unaltered by Phase 10. Phase 10 definitions: `CompositeSharp p M := ∀r e, r.Prime→1≤e→r^e∣M→orderOf(4:ZMod(r^e))∣p*(M−1)` (Net ll.297–299); `ReciprocalCompositeSupply k := ∀B,∃p M, B<p∧p.Prime∧2<p∧1<M∧Odd M∧Coprime p M∧p∣4^M−k∧M∣4^p−k∧CompositeSharp p M` (ll.428–431). Upstream: `admissibleFourPrimes` (Phase9 ll.40–41), `ReciprocalFourPrimeSupply` (ll.468–472).

Exact types (hypotheses → conclusion):

| # | Theorem | Hypotheses | Conclusion |
|---|---|---|---|
|1|`squarefree_anchored_network_mem_A_iff` (Net 151)|`Even k`,`1≤c`,`∀p∈S` prime `>2`|`2^c*∏S∈A k ↔ 2^c∣k ∧ ∀p∈S, 4^(2^(c−1)*∏erase)=k` mod p|
|2|`neutral_rest_cycle_mem_A_iff` (Net 248)|`Even k`, odd primes, `pred p∈S.erase p∧4^(pred p)=k`|`2*∏S∈A k↔∀p, k^(rest prod)=k` mod p — **c=1 built in**|
|3|`two_mul_prime_mul_composite_mem_A_iff` (Net 305)|`Even k`, prime `p>2`,`1<M` odd, coprime, `p∣4^M−k`,`M∣4^p−k`|`2pM∈A k↔CompositeSharp p M`|
|4|`reciprocalCompositeSupply_implies_infinite` (Net 435)|`Even k`,`k≠0`, CompositeSupply|`(solutionSet k).Infinite`|
|5|`reciprocalFourPrimeSupply_implies_composite` (Net 457)|FourPrimeSupply|CompositeSupply|
|6|`k_neg_six_three_cycle_not_mem_A` (Net 501)|—|`5∣4^79+6∧103∣4^5+6∧79∣4^103+6∧81370∉A(−6)`|
|7|`k_neg_eight_non_cyclic_mem_A` (Net 524)|—|`2838∈A(−8)`|
|8|`k_four_c2_unweighted_cycle_counterexample` (Net 537)|—|`2·11·31·41∈A4∧4·11·31·41∉A4`|
|9|`naive_composite_counterexample_ten` (Net 566)|—|`71∣4^2307−10∧2307∣4^71−10∧327594∉A10`|
|10|`composite_only_two_witness` (Net 595)|—|`215326∈A2`|
|11|`orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex` (Str 47)|`1≤M`|`orderOf(2^M mod oddPart M)=outsideOrderIndex M`|
|12|`preseed_adjoin_prime_iff` (Str 65)|`1≤M`, prime `p`,`¬p∣2M`|`Mp∈A k↔2^(v₂M)∣k∧p∣2^M−k∧(2^M)^p≡k` mod oddPart|
|13|`mem_A_le_abs_mul_pow_outsideOrderIndex` (Str 163)|`k≠0,±1`,`n∈A k`|`n≤|k|(|k|^X(n)+1)`|
|14|`admissibleFourPrimes_discreteLog_endpoint_finite` (Str 207)|`k≠0`,`∀a≤A,k≠4^a`|endpoint set `.Finite`|
|15|`exists_admissible_gt_and_log_far` (Str 265)|`k≠0,±1`,`∀i k≠±2^i`,`B A`|`∃p a, B<p∧p admissible∧a<ord∧4^a=k∧A<a∧A<ord−a`|
|16|`odd_squarefree_cross_criterion` (Str 299)|`Odd n`,`Squarefree n`|`n∈A k↔∀p, p.Prime→p∣n→2^(n/p)=k` — **prime quantifier**|
|17–19|`k_125_witnesses`, `k_neg_six_new_pair_witness`, `k_14_new_pair_witness`|—|ground memberships in `A125`, `A(−6)`, `A14`|

Redundant-but-explicit `_` hypotheses (`Even k` in #1, `k≠0` in #4/#14, `k≠−2^i` in #15) are documented in-file and weaken nothing on their domains.

## 3. Complete mathematical argument

**All Wave 2 repairs incorporated in the Lean types:** (i) #2 has no `c` — conclusion is literally `2*∏S`, proved via #1 at `c=1` (Net ll.255–256); #8 formalizes the `c=2` failure. (ii) #16 quantifies `∀p, p.Prime→p∣n→…` (Str l.301), rejecting the false all-divisors reading. (iii) #14 assumes `k≠0` and `∀a≤A,k≠4^a` (Str ll.207–208); `b≥1` is proved (l.229), `4^b·k−1≠0` via `4∣1` contradiction (ll.242–248); #15 derives `k≠4^a` from `k≠2^i` and gets log existence from Phase 9 (l.282). (iv) `CompositeSharp` quantifies over **all** `r^e∣M`: necessity is proved for arbitrary `r^e∣M` by unit cancellation (Net ll.360–365), sufficiency uses maximal powers `r^(factorization)` (ll.381–398) — equivalent formulations, iff proved directly, no gap.

Core proofs are sound CRT/Fermat arguments (#1, #12), Phase 6 collapse at `k=2^M` (#11), and factorization assembly (#16). **No circularity:** `CompositeSharp`/`ReciprocalCompositeSupply` are defined from order/divisibility data only, never from `A k`/infinitude; Phase 10 imports only Phase 9/6; `Main.lean` imports Phase 10 after Phase 9 (ll.38–39).

## 4. Counterexamples and edge cases examined

None within stated hypotheses. Checked: `S=∅` in #1; `|S|=1` in #2 (hypotheses unsatisfiable, schema non-vacuous for `|S|≥2`); `M` prime/prime-power and `M=1` excluded in #3; `n=1` in #16; `M=1,2^a` in #12; `p=3`; `A=0` in Lemma U; `k=4^s,A≥s` threshold exclusion. Outside-hypothesis failures are formalized as #6/#8/#9. All witnesses are kernel `decide`/`norm_num` — no `native_decide` in either file.

## 5. Sources consulted

`Phase10ReciprocalNetworks.lean`, `Phase10StructuralAndObstructions.lean`, `Statement.lean`, `Main.lean`, `axiom_audit_phase10.txt`, consumed Phase 9 definitions, and Wave 2 reports `w2_referee_leads1_2.md` §7 / `w2_referee_leads3_4_5.md` §§3.4–3.5.

## 6. Lean declarations or computational artifacts proposed

None proposed; audit only. This session: `lake build` — **completed successfully (8250 jobs)**; captured output grep-verified free of `sorry`/`error:` and of any "declaration uses sorry" warning (numerous pre-existing linter warnings in older modules only; none referencing Phase 10). Independent parse of the axiom audit: **367 entries, unique tokens exactly `{propext, Classical.choice, Quot.sound}`** — zero `sorryAx`/custom axioms; all 19 Phase 10 theorems present (audit ll.485–511), each `[propext, Classical.choice, Quot.sound]`. Text search: no `sorry/admit/axiom/native_decide/ofReduceBool/trustCompiler/Unsafe` in either Phase 10 file.

## 7. Remaining gaps

No blocking formalization gaps. Programme gaps: full Erdős 479 for `K_remaining` remains open — the supply hypotheses are discharged nowhere unconditionally, so #4 gives no new infinitude; Lemma U/bound are obstructions. Cosmetic: correct "18"→"19" in the prompt/manifest; `Main.lean` header enumeration stops at Phase 9 though imports exist.

## 8. Candid confidence assessment

**PASS, ≥99% confidence.** Statements, repairs, non-circularity, and the exact three-axiom trust base rest on this session's successful full build, independent audit parse, and line-by-line inspection. The 18-vs-19 discrepancy is in the commissioning prompt only; the extra theorem (`k_14_new_pair_witness`) audits cleanly, enlarging the verified content.
