# Phase 8 — Transfer-Theorem Graph & Seed Reachability (`Track B`)

## 1. Audited Transfer Theorems (Phases 4–7 + Phase 8)

All parameter-transfer theorems in `ProofGen/Erdos479/*.lean` were audited directly from source:

| # | Lean Identifier | File | Edge `c → f(c)` | Unconditional Infinitude Edge? | Key Restrictions |
|---:|---|---|---|---|---|
| 1 | `alekseyev_map_mem_A` | `Recurrences.lean` | `c → 2^(2^r(c-1))` | **Yes** (`c ≥ 2`) | Target always `2^i` (already solved) |
| 2 | `even_or_odd_power_transfer_mem_A` | `SubclassClassification.lean` | `c → c^m` | **No** (`p ∣ t` depends on witness) | Euler branch unconditional via #4 |
| 3 | `odd_prime_pow_transfer_mem_A` | `SubclassClassification.lean` | `c → c^(p^r)` | **No** (`p ∣ t` on witness `t ∈ A c`) | Vacuous when `p ∣ c` |
| 4 | `even_or_odd_power_transfer_infinite` | `SubclassClassification.lean` | `c → c^m` | **Yes** | `2 ∣ m → Even c`; `∀ odd p ∣ m, p-1 ∣ m ∧ p ∤ c` |
| 5–6 | `even_base_unified_power_transfer_*` | `SubclassClassification.lean` | `c → c^m` | **Yes** | `Even c`, `Even m`, `gcd(|c|, oddPart m) = 1`, `∀ odd p ∣ m, p-1 ∣ m` |
| 7–8 | `even_base_two_pow_transfer_*` | `SubclassClassification.lean` | `c → c^(2^r)` | **Yes** | `Even c` |
| 9 | `exact_power_transfer_zero_iff` | `TransferAndMultiplicity.lean` | `0 → 0^m` | **Yes** (`m = 2^r`) | `c = 0` already infinite |
| 10–12 | `exact_power_transfer_mem_A_iff` / `power_transfer_*` | `TransferAndMultiplicity.lean` | `c → c^m` | **No** (witness-dependent) | Exact iff criterion at witness `t ∈ A c` |
| 13 | `exact_neg_power_transfer_mem_A_iff` | `Phase6PrimePowerGap.lean` | `c → -(c^m)` | **IMPOSSIBLE** (`finite_neg_power_transfer_domain`) | Domain bounded by `|c|` |
| 14–15 | `mod_six_eq_five_pow_three_pow_*` | `Phase6PrimePowerGap.lean` | `c → c^(3^r)` | **Yes** | `c % 6 = 5` |
| 16–18 | `mod_six_eq_five_pow_quad_chain_*` | `Phase7PrimePowerGap.lean` | `c → c^m` | **Yes** | `c % 6 = 5`, `m` odd, `∀ q≠3 ∣ m, q ∤ c ∧ (q-1)/2 ∣ m ∧ (2c/q)=1` |
| 19–20 | `even_order_power_transfer_*` | `Phase7PrimePowerGap.lean` | `c → c^m` | **Yes** | `Even c ≠ 0`, `∀ odd p ∣ m, p ∤ c ∧ ord_p(2) ∣ m ∧ ord_p(c) ∣ m` |
| **21** | **`odd_order_power_transfer_*`** *(Phase 8)* | `Phase8TransferGraph.lean` | `c → c^m` | **Yes** | `c % 2 = 1`, `Odd m`, `∀ q ∣ m, q ∤ c ∧ ord_q(4) ∣ m ∧ ord_q(2c⁻¹) ∣ m` |
| **22** | **`gap_prime_power_transfer_iff`** *(Phase 8)* | `Phase8TransferGraph.lean` | `k → k^(ℓ^r)` | **No** (`ord_ℓ(2) ∣ t - 1`) | Exact iff for `ℓ ∣ 2 - k` |

---

## 2. Typed Directed Transfer Graph & Saturation Laws (Phase 8)

```mermaid
flowchart LR
  Known["Known Infinite Domain:<br/>Powers of {0, 1, -1} union {+-2^i} stay inside that domain"] -. "Cannot enter K_remaining" .-> Krem
  subgraph Krem["K_remaining (ALL components currently SEEDLESS)"]
    EvenC["Even c (c != 0)"] -- "even_order_power_transfer (2|m, m>1 => c^m > 0)" --> EvenPos["c^m > 0 (Even, 1-step collapsed)"]
    Odd5["c === 5 (mod 6)"] -- "odd_order_power_transfer (3|m, ord_q(4)|m, ord_q(2c^-1)|m)" --> Odd5Out["c^m === 5 (mod 6) (sign preserved)"]
    Odd13["c === 1 or 3 (mod 6)"] -- "odd_universal_transfer_obstruction" --> Isolated["Isolated {c} (no unconditional m > 1)"]
    NegTarget["-(c^m)"] -- "finite_neg_power_transfer_domain (<= |c|)" --> Blocked["BLOCKED (finite domain)"]
  end
```

### Phase 8 Saturation & Separation Theorems ([Phase8TransferGraph.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase8TransferGraph.lean))
1. **Strict Extension of Odd-Base Transfer (`odd_order_power_transfer_infinite`)**:
   Replaces `(q - 1)/2 ∣ m ∧ ((2c/q)) = +1` with $\mathrm{ord}_q(4) \mid m \land \mathrm{ord}_q(2 c^{-1}) \mid m$. Strictly separates from Phase 7 via:
   - `neg_ninety_one_pow_657_infinite`: $c = -91, m = 3^2 \cdot 73 = 657$ ($(73-1)/2 = 36 \nmid 657$).
   - `fifty_three_pow_5414031_infinite`: $c = 53, m = 3^2 \cdot 7 \cdot 19 \cdot 4523 = 5414031$ ($(4523-1)/2 = 2261 = 7 \cdot 17 \cdot 19$, blocked by $17$).
2. **Exact Odd-Base Scope Law (`odd_order_power_transfer_forces_mod_six_eq_five`, `three_base_no_nontrivial_power_transfer`)**:
   Every $m > 1$ satisfying `odd_order_power_transfer` forces $3 \mid m \land c \equiv 5 \pmod 6$. For $c \equiv 1, 3 \pmod 6$, universal transfer `∀ t ∈ A c, m * t ∈ A (c^m)` ($m > 1$) forces `m.minFac ∣ 2 - c` and `ord_{m.minFac}(2) ∣ t - 1` on all `t ∈ A c`; for $c = 3$, `m ∈ A (3^m) → m = 1` unconditionally.
3. **Even-Base Saturation & Sign Collapse (`even_universal_power_transfer_iff`, `even_order_power_transfer_forces_even_m`, `even_order_power_transfer_mul_closed`)**:
   `even_order_power_transfer_mem_A` is exact for universal transfer $\forall t \in A(c), m t \in A(c^m)$, every $m > 1$ forces `Even m` and $c^m > 0$ (negative even bases never reach negative powers for $m > 1$), and multi-step chains collapse into a single multiplication $m_1 m_2$.

---

## 3. Symbolic Reachability $R(k_0)$ & Strategic Seed Coverage

From [transfer_graph_audit.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/transfer_graph_audit.py) and [transfer_graph_results.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/transfer_graph_results.json) ($m \le 500$ sample counts):
- **Even $c \neq 0$** (e.g., $c = -26, 18, -54, 6, -6, 10, -10$):
  $$R(c) = \{c\} \cup \{c^m : m \ge 2 \text{ even},\; \forall \text{ odd prime } p \mid m,\; p \nmid c \land \mathrm{ord}_p(2) \mid m \land \mathrm{ord}_p(c) \mid m\}.$$
  Includes all $c^{2^r}$; for $m \le 500$, reaches $21$ exponents for $c = \pm 6, \pm 12$, $22$ for $c = 18$, $41$ for $c = \pm 10$, $51$ for $c = \pm 14$. **Unreachable**: all odd $m > 1$, all $p \mid c$, and all negative $-(c^m)$ ($m \ge 2$).
- **$c \equiv 5 \pmod 6$** (e.g., $c = 5, -7, 11, -13, 53$):
  $$R(c) = \{c\} \cup \{c^m : m \text{ odd},\; 3 \mid m,\; \forall \text{ prime } q \mid m,\; q \nmid c \land \mathrm{ord}_q(4) \mid m \land \mathrm{ord}_q(2 c^{-1}) \mid m\}.$$
  Preserves sign and $\equiv 5 \pmod 6$; always contains $c^{3^r}$.
- **$c \equiv 1, 3 \pmod 6$** (e.g., $c = 3, -3, -5, 7, 9, -9$):
  $R(c) = \{c\}$ (isolated vertices).

**Seedless Connected Components Warning**: Every vertex and component inside $K_{\mathrm{remaining}}$ is currently **seedless** (no vertex has an unconditional proof of $(A(c)).\mathrm{Infinite}$). No conditional transfer edge may be used to claim infinitude until its seed vertex is proved unconditionally.
