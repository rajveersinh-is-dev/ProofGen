Project A109905 — Wave 28 Agent 4: 28-Wave Master Synthesis

# 1. Verified Unconditional Core
Status: 197 Lean 4 VERIFIED theorems (axiom-audited, zero sorry); 201+ is the W28 target, not yet a verified count.
Theorems labelled PROVED below have prose proofs in the Wave manuscripts; they are not claimed Lean-transcribed until a declaration checks.
Reading rule: snake_case labels are Lean declarations only when their files compile in the full build; programme labels are not double-counted.

**Programme A — analytic core.**
PROVED prose: Theorem PD-1D-BV gives ≥25.0% of values in every fixed progression n≡r (mod M), with δ=0 the optimum. VERIFIED Lean: moment_no_go_two_atom excludes a two-atom improvement beyond that bound.
PROVED analytic: Theorem P6-Brun-Richert (zero black box) proves ≥cN/(logN)² distinct N^{1/22}-rough P₆ values in S(N). VERIFIED Lean: richert_ideal_min_eq proves the Brun P₅ no-go at ideal minimum 6.8847, and not_dvd_P_sq_of_ram_simple excludes the ramified-square shortcut.

**Programme B — arithmetic exclusions.**
VERIFIED: no_zero_ge_fortynine (49≤N, ¬N.Prime), no_zero_even_ge_fiftyeight, no_zero_with_card_S_lt_twelve (12≤|S(N)|), squarefree_of_card_S_eq_zero, smallest_prime_factor_le_half.
VERIFIED: survFactor_mul_of_dvd_rad, card_S_lift_of_rad, gcd_P_shift_dvd, coprime_P_add_two_of_coprime_n, primorial_horn_one_bis, covering_per_prime_ordering, omega_N_minimal_unit_int.
PROVED analytic inputs: Theorem J2-Brun, threshold `r^{11}(log r)^{14}`, and `∑_{Q_out ∩ [z, N/2]} 1/q ≫ 1/(log N)²` — each unconditional only within its stated range.

# 2. Closed / Refuted / No-Go Routes
One line, Waves 1–28: two-atom moment beats to PD-1D-BV; δ≠0 optima; Brun P₅ existence at σ≤6.8847; ramified P² divisors; exceptions with |S(N)|<12; non-squarefree lifts; spf>N/2; non-dividing gcd shifts; coprime P+2 shortcuts; primorial Horn-1 below threshold; J2-Brun beyond r¹¹(logr)¹⁴ without new error control; per-prime saturation of the outer reciprocal sum; unordered covering; ω(N) integrality escapes; Chen/BFI/Wu black-box iteration; effective PD from averaging alone; pointwise conclusions from ∑R(N)∼CX; primorial (loglogN)² cancellation without uniformity; enlarging Q_out^* alone beyond Y≲logN; assuming a Bunyakovsky-type prime theorem.
Each is closed only as stated; none is evidence for the terminal instance.

# 3. Exact CITATION_GAPs & HEURISTICs
CITATION_GAP: Chen 1978 (25.53%), BFI 1986 Theorem 10 (28.57%), and Wu 2004 (29.27%) are not available as checked, hypothesis-exact Lean black boxes matching our normalisations; quoting their percentages proves nothing here.
CITATION_GAP: DHR P₅ requires σ<6.389; our verified ideal minimum is 6.8847, so that route is numerically closed, not merely uncited.
HEURISTIC / unproved hypotheses: PD-Effective (H-EffBV) for an effective 25% progression bound; `∑ R(N) ~ C X` pointwise transfer; `P_r#` `(loglog N)²` cancellation with uniform error; any Q_out^* covering beyond tested ranges.
Heuristics guide search only; none enters the VERIFIED count.

# 4. The Exact Terminal Frontier (Class 1 / Difficulty 5)
Outcome A — conjecture: produce, for explicit `N > 10^9` (in the `≥49` regime, even and odd, with `12 ≤ |S(N)|`), a certificate that Q_out^* covering extends beyond the present `Y ≲ log N` barrier, or a counterexample `N > 10^9` where it provably fails.
Outcome B — noAdditionalZeros: prove a uniform-in-N, single-variable prime theorem for `−k²+Nk+1` in discriminant `D=N²+4`, strong enough to exclude additional zeros for all large N, without averaging, progression density, or finite census extrapolation.
Either outcome resolves the stated terminal barrier (A positively/negatively for the asserted range, B globally); neither is presently proved, and no finite computation substitutes for B.
A109905 remains open: the terminal step is exactly one of those two families.
Next: search Outcome A at the smallest admissible `N > 10^9`; if the `Y ≲ log N` barrier proves structural, redirect effort to Outcome B.

Summary: 197 Lean-verified theorems and the prose programme above are real, unconditional progress, heading to 201+ only after W28 verification.
Closed routes and citation gaps are exact; heuristics remain hypotheses, not lemmas.
A109905 is NOT resolved: an Outcome A certificate or an Outcome B uniform prime theorem is still required.