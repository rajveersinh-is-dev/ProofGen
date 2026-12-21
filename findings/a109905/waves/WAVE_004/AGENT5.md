# WAVE_004 Adversarial Audit — Agents 1, 2, 3

**Reported state (accepted as given, not re-checked this turn):** 6 Lean theorems in the Wave 4 batch are built in `ProofGen/A109905/`; 85 theorems audited; `lake build` exit 0; axiom audit standard only. I was instructed not to call tools, so no source file was re-read here. Every verdict below is therefore *conditional* on cited evidence, not a verified PASS.

## Agent 1 — C_S proof for d4 > K

Adversarial questions that must have explicit answers:

- Is `K` an **explicit absolute constant**, or only `∃ K`? A bare existence statement cannot be composed with later phases that need a numeric range.
- Is the bound `d4 > K` **uniform** in all parameters, including the degenerate cases (`d4` small, `K` negative, empty index sets)?
- Does the proof consume Lemma C1 / D1 **with exactly their stated hypotheses**, or is one hypothesis silently discharged by assumption?
- At the boundary, is the **strict** inequality obtained strictly (not by strengthening a `≥`)?
- Is any step closed by a numerical check that is not kernel-verified?

## Agent 2 — g_2(M; A): elementary Brun vs. beta-sieve

- Does the elementary Brun argument deliver the **required constant**, or merely the right order of magnitude? Beta-sieve is sharper; if the proof claims Brun suffices, show the constant is still strong enough for the downstream assembly.
- **Parity barrier:** if `g_2` claims a *lower* bound by pure sieve, treat that as suspect and demand the auxiliary device that breaks parity.
- Check the sieve **dimension** (should be 2) and that the sifting range covers `M` up to the needed limit.
- Is the bound **uniform in A**? Pointwise-in-A results must not be silently turned into uniform ones.

## Agent 3 — Theorem PD: exact constant c_0 and SW/Selberg errors

- Is `c_0` **exactly** the singular-series product? Hunt for a dropped or doubled factor (classic `2` and `1/2` errors).
- **Siegel–Walfisz is ineffective** for a real exceptional character. Does any part of the proof require effectivity? If so, this is a real gap, not a cosmetic one.
- Are the SW and Selberg remainder terms `o(main term)` **uniformly** over the residue classes and moduli actually used, and is the modulus range within the SW range?

## Cross-cutting

Exit 0 with standard axioms is **necessary, not sufficient**: it does not certify that `Statement.lean` matches the intended claim, that hypotheses are non-vacuous, or that constants are correct. Demand the axiom list per theorem and a statement-integrity diff.

---

**Summary**
1. The build/axiom claims are accepted as reported but were not independently re-verified this turn.
2. Agents 1–3 each carry one high-risk point: uniformity of `K`, sieve constant/parity, and the `c_0` constant plus SW effectivity.
3. Verdict: **conditional**, pending itemized evidence for each bullet above.