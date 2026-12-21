## A109905 Wave 20 Synthesis
### 20-Wave State of the Art: Exact Gap Matrix Separating A109905 From Resolution

**Status statement up front.** A109905 is *not* resolved. Nothing below closes the problem; every entry is either a bounded tool, an exhausted route, or a named citation gap.

---

### 1. Unconditional Machine-Verified & Proved Theorems
`VERIFIED` = checked in ProofGen Lean 4 (axiom-audited). `PROVED` = rigorous prose only, not yet formalised.

| Item | Status | Content |
|---|---|---|
| `PD-1D-BV` | PROVED | liminf #{n ≤ X : a(n) > 0}/X ≥ 1/4 = 25.0% |
| `moment_no_go_two_atom` | PROVED | moment method is a no-go for the two-atom configuration |
| `delta = 0` optimality | PROVED | zero shift is optimal in the current parameterisation |
| `J2-Brun` | PROVED | g₂(M; A) ≤ K r¹¹ (log r)¹⁴, zero black box |
| DHR `J2` | PROVED | sharpened r⁵ (log r)⁸ |
| Exact Survivor Theorem | PROVED | survivor set exactly characterised |
| `survFactor_eq_card_survivors` | **VERIFIED** | survivor factor = cardinality of survivors |
| `5 ≤ \|S(N)\|` | **VERIFIED** | at least five survivors |
| Primorial Horn I-bis | PROVED | \|Q_in\|+\|Q_ram\| ≤ 20 at 10⁹; (3+o(1)) log N/loglog N |
| `Q_out ≥ 7` | **VERIFIED** | at least seven outer primes |
| `conic_mod_prime_card` | **VERIFIED** | cardinality of the conic over a prime field |
| `Y ≤ log N` | PROVED | CRT prescription limit |
| `K = Q(√(N²+4))` | PROVED | norm, genus and conjugation data computed |

---

### 2. Exhausted / Refuted / Non-Applicable Routes

- **Theorem C** — insufficient density output.
- **Poly factorization** — no gain over the base bound.
- **Smoothness/Baker** — linear-forms constants too weak.
- **Divisibility closure** — does not terminate.
- **Kanold 3^r** — bounds too lossy here.
- **Brun pure sieve** — parity obstruction, no positive density.
- **Higher-moment upper bounds** — no-go (`moment_no_go_two_atom`).
- **Signed weights** — cancellation unprovable.
- **Truncation** — loses the needed range.
- **Circle method Q ~ X / Q = (log X)^B** — both regimes fail.
- **Fix-j BV** — only yields 1/4.
- **Smooth p−1** — density zero.
- **FI / HB / Maynard 2020 / Merikoski** — not applicable to this shape.
- **GRH / EH / Cramér alone** — insufficient without a density input.
- **Structured families** — handled, but not exhaustive.

---

### 3. Exact `CITATION_GAP`s

| Source | Imported constant | Effective density |
|---|---|---|
| `PD-Effective (H-EffBV)` | explicit constants missing | — |
| Chen 1978 | 7.8342 | 25.53% |
| BFI 1986, Thm 10 | 4/7 | 28.57% |
| Wu 2004 | — | 29.27% |

The best cited number is 29.27%, still far from a resolution.

---

### 4. The Single Exact Terminal Gap

- **Outcome A (`conjecture`):** the terminal gap is an *unconditional, effective* sharp-threshold density statement with explicit constants and no unproved hypothesis.
- **Outcome B (`noAdditionalZeros`):** the terminal gap is the exclusion of additional zeros in the relevant L-functions beyond the known zero-free region.

Neither is reachable by repackaging existing sieves: the constant gap (25% → 29.27% → sharp) is the same gap that blocks every route above. Closing it is a **Class 1 (paper-worthy), Difficulty 5** problem requiring a genuinely new analytic-number-theory idea, not a formalisation trick.

---

**Summary.**
1. A109905 remains open; Wave 20 produced four Lean-verified structural lemmas and a sharp no-go.
2. Every analytic route is exhausted or citation-gapped at ≤ 29.27%.
3. Resolution needs a new idea of Class 1, Difficulty 5.