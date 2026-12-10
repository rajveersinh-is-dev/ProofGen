---
description: Search Mathlib/project sources for exact lemma names and signatures (background, read-only)
agent: mathlib-scout
subagent: true
---

Search Mathlib (`.lake/packages/mathlib`) and ProofGen sources for:
$ARGUMENTS

Per skill `mathlib-search`: return exact declaration names, full
signatures copied from source (file:line), argument-order pitfalls,
and deprecation notes. If a needed lemma does not exist, say so
and name the closest existing tools. Do not guess names.
