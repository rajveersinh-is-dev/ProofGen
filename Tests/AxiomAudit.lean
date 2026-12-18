import ProofGen

/-!
# Compile-time axiom audit of `ProofGen`

Every non-internal theorem in the `ProofGen` namespace must depend only on
Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The `#axiomAudit` command inspects the environment at compile time and fails
elaboration (via `throwError`) if

* no non-internal `ProofGen` theorem is found at all, or
* any theorem depends on `sorryAx` or another non-standard axiom.
-/

open Lean Elab Command

/-- Audit all non-internal `ProofGen.*` theorems against the standard axiom set. -/
elab "#axiomAudit" : command => do
  let env ← getEnv
  let std : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut total : ℕ := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (name, cinfo) in env.constants.toList do
    if (`ProofGen).isPrefixOf name && !name.isInternal then
      match cinfo with
      | .thmInfo _ =>
        total := total + 1
        let axioms ← collectAxioms name
        let unexpected := axioms.filter fun a => !std.contains a
        if !unexpected.isEmpty then
          bad := bad.push (name, unexpected)
      | _ => pure ()
  if total == 0 then
    throwError "axiom audit: no non-internal ProofGen theorems found"
  if !bad.isEmpty then
    let lines := bad.toList.map fun (n, ax) =>
      s!"  {n}: {ax.toList}"
    throwError m!"axiom audit failed for {bad.size} theorem(s):\n{String.intercalate "\n" lines}"
  logInfo m!"axiom audit passed: {total} ProofGen theorems use only [propext, Classical.choice, Quot.sound]"

#axiomAudit
