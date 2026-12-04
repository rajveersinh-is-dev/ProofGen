# ProofGen Verifier Plugin Rules

When `proofgen-verifier` is enabled:
1. Activate `formalize-theorem` before encoding any new informal theorem into formal syntax.
2. Activate `prove-and-verify` for every proof task; never declare a proof complete without a clean exit-0 build and axiom audit.
3. Activate `audit-proofs` before final delivery or whenever reviewing existing proof files.
4. Reject any attempt to use `sorry`, `admit`, `Admitted`, `oops`, or unapproved axioms as a final state.
