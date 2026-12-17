# Phase 7 — Track D: Exponent Alignment & Anti-Circularity Audit

## 1. Audited Alignment Criteria (Phases 5–6 Baseline)

Across [ReductionAudit.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ReductionAudit.lean) and [Phase6MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase6MonomialAndAlignment.lean), the project contains:
- `ExpFamAP k`: $\exists D > 0, s_0$ such that $\forall t, \exists Q$ odd $> 2^t$ aligned with $s_0 + D t$.
- `ExpFamPoly k` (repaired uncommitted addition): replaces $s_0 + D t$ with $s_0 + D t^r$.
- `ExpFamSeq k s` (repaired uncommitted addition): replaces $s_0 + D t$ with a prescribed sequence $s : \mathbb{N} \to \mathbb{N}$ (plus `expFamSeq_neg_one_three_pow` for $k = -1, s(r) = 3^r$).
- `NAPUnbounded k`: $\forall B, \exists s, Q$ odd $> B$ with $Q \mid 2^s - k$ and $Q \equiv s \pmod{\mathrm{ord}_{p^e}(2)}$ for all odd $p^e \mid Q$.
- `RecurrenceAlign k` and `GoodBlockStep k m Q`.

---

## 2. Phase 7 Anti-Circularity Refutations & Scope Theorems

### 2.1 `NAPUnbounded` Is Circular on Odd `k` (`odd_k_NAPUnbounded_iff_infinite`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))
- **Statement**: For **every** odd $k \in \mathbb{Z}$ (`k % 2 = 1`), including all prime-power gap values:
  $$\mathrm{NAPUnbounded}(k) \iff (\mathrm{solutionSet}\; k).\mathrm{Infinite}.$$
- **Proof**: $(\Rightarrow)$ holds by `NAPUnbounded_implies_infinite` (with `k ≠ 1` forced at `B = 1`). $(\Leftarrow)$ holds because every $n \in A(k)$ for odd $k$ is odd (`odd_of_mem_A_of_odd`), so taking `s := n, Q := n` makes `Q ≡ s [MOD ...]` hold by reflexivity.

### 2.2 Even `0 < s < Q` Fails to Break Circularity (`odd_gt_one_exists_lt_aligned`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))
- **Statement**: For **every** odd $Q > 1$ in $A(k)$, setting $s := Q \bmod \mathrm{ord}_Q(2)$ satisfies $0 < s < Q$, $Q \mid 2^s - k$, and $Q \equiv s \pmod{\mathrm{ord}_{p^e}(2)}$ for every $p^e \mid Q$.
- **Proof**: $\mathrm{ord}_Q(2) \mid \varphi(Q) < Q$, and $\mathrm{ord}_Q(2) \nmid Q$ because for $p = Q.\mathrm{minFac}$, $1 < \mathrm{ord}_p(2) \mid p - 1$ cannot divide $Q$ without contradicting minimality of $p$.
- **Moral**: Any non-circular `NAP`-type criterion **must** prescribe $s$ prior to choosing $Q$ (as in `ExpFamSeq` or `ExpFamSeqOn`), never quantify `∃ s Q` post hoc.

### 2.3 Neither `NAPUnbounded` nor `ExpFamSeq` Is Necessary for Infinitude (`not_NAPUnbounded_neg_two`, `not_ExpFamSeq_neg_two`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7MonomialAndAlignment.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7MonomialAndAlignment.lean))
- **`mem_A_neg_two_of_odd_eq_one`**: Every odd $n \in A(-2)$ equals $1$ (via `two_pow_mul_odd_gt_one_not_mem_neg_two_pow` at `a = 0`).
- Therefore `¬ NAPUnbounded (-2)` and `∀ s, ¬ ExpFamSeq (-2) s`, even though `(solutionSet (-2)).Infinite` (`erdos_479_neg_two_pow`).

---

## 3. Implication Structure & Remaining Obligation

```mermaid
flowchart LR
  ExpAP["ExpFamAP k"] --> ExpPoly["ExpFamPoly k"]
  ExpPoly --> ExpSeq["∃ s, ExpFamSeq k s"]
  ExpSeq --> NAP["NAPUnbounded k"]
  Rec["RecurrenceAlign k"] --> Inf["(solutionSet k).Infinite"]
  GB["∃ m₀ ∈ A k, ∀ m ∈ A k, ∃ Q, GoodBlockStep k m Q"] --> Inf
  NAP --> Inf
  Inf -- "k odd (circularity!)" --> NAP
  Inf -. "FALSE at k = -2" .-> NAP
```

**Unresolved Obligation**: No unconditional derivation of `ExpFamSeq k s`, `RecurrenceAlign k`, or universal `GoodBlockStep` exists for any $k \in K_{\mathrm{remaining}}$.
