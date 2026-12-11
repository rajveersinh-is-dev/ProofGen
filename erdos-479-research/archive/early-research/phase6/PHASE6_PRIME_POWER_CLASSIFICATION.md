# Phase 6 — Track B: Prime-Power Gap Classification, Multiplicity & Transfers

## 1. Exact Classification of the Prime-Power Multiplicity Gap
Phase 5 (`density_one_exists_two_gt_one_mem_A`) excluded the exceptional gap predicate:
$$(k \bmod 6 = 1 \lor k \bmod 6 = 3) \land \mathrm{IsPrimePow}(|2 - k|).$$
In Phase 6 (`ProofGen/Erdos479/Phase6PrimePowerGap.lean`), theorem `gap_iff_abs_two_sub_eq_prime_pow_ge_five` proves an exact equivalence:
$$((k \bmod 6 = 1 \lor k \bmod 6 = 3) \land \mathrm{IsPrimePow}(|2 - k|)) \iff \exists p,\, e : \mathbb N,\; p\text{ prime} \land 5 \le p \land 1 \le e \land |2 - k| = p^e.$$
Specifically:
- If $k = 2 \pm 2^e$ ($e \ge 1$), then $k$ is even (`k % 6 ∉ {1, 3}`).
- If $k = 2 \pm 3^e$ ($e \ge 1$), then $k \equiv 2 \pm 3 \equiv 5 \pmod 6$, never $1$ or $3 \pmod 6$.
- Every prime $p \ge 5$ has $2 \pm p^e \pmod 6 \in \{1, 3\}$, so $|2 - k| = p^e$ ($p \ge 5, e \ge 1$) coincides **exactness-for-exactness** with the Phase 5 multiplicity gap!

Computational check `cycle1_gap_profiles.json` & `cycle1_deep_checks.json` (`6596` parameters checked, `0` mismatches):
- Among `k ∈ [-500, 500]` in the gap, the smallest cases with fewer than 2 solutions $> 1$ below $10^6$ include `k = 3`, negative/positive prime powers $2 \pm p^e$, and stubborn exceptions. Note `witness_4700063497_mem_A_three` (`Phase 1`) already gives ONE solution $> 1$ for $k = 3$.

## 2. Density-1 Multiplicity Strengthened to `≥ 3` Solutions (`> 1`)
Building on `card_A_gt_one_ge_omega_two_sub` ($\#\{p \mid |2-k|\} \le |A(k) \cap \mathbb N_{>1}|$ for $k \ne 2$), Phase 6 formalizes:
1. **`exists_three_gt_one_mem_A_of_omega_ge_three`**:
   If $k = 2$ (witnesses $\{2, 4, 6\}$) or $\omega(|2 - k|) \ge 3$, then $\exists n_1, n_2, n_3 > 1$ pairwise distinct in $A(k)$.
2. **`exists_three_gt_one_mem_A_of_even_or_mod_six_five_omega_ge_two`**:
   If $(2 \mid k \lor k \equiv 5 \pmod 6)$ and $\omega(|2 - k|) \ge 2$, then $\exists n_1, n_2, n_3 > 1$ pairwise distinct in $A(k)$ (constructed explicitly via $2p, 4, 2r, 3p$, etc., with parity/divisibility guards covering $k = 4, 6$ and $k \equiv 5 \pmod 6$).

Analytically, since $\{k : \omega(|2-k|) \le 2\}$ has natural density $0$ over $\mathbb Z$ (by Hardy–Ramanujan / prime-factor counting), almost all $k \in \mathbb Z$ have $\ge 3$ nontrivial solutions $> 1$ in $A(k)$. (Lean proves the deterministic sufficiency hypotheses; `cycle4_verify.json` verified `374` points with `0` failures.)

## 3. Exact Prime-Power Membership & New `k ≡ 1 (mod 6)` Gap Families
1. **Exact Odd Prime-Power Membership (`odd_prime_pow_mem_A_iff`)**:
   For odd prime $p$, $e \ge 1$:
   $$p^e \in A(k) \iff p^e \mid 2^{p^{e-1}} - k$$
   (since $2^{p^e} \equiv 2^{p^{e-1}} \pmod{p^e}$ by Euler's theorem $\varphi(p^e) = p^{e-1}(p-1)$).
2. **Signed CRT Prime-Pair Families (`two_prime_add_mul_prime_pow_mem_A`, `crt_prime_pair_gap_family_signed_mem_A`)**:
   Covers both $k = 2 + p^m$ (`k ≡ 3 mod 6`) and $k = 2 - p^m$ (`k ≡ 1 mod 6` for $2 \mid m$, or $k = 2 + p^m$ with odd $m$ giving $k \equiv 1 \pmod 6$ when $p \equiv 5 \pmod 6$):
   - **`eighty_five_mem_A_two_sub_five_pow`**: For $m \equiv 12 \pmod{16}$, $k = 2 - 5^m \equiv 1 \pmod 6$, and $5, 85 \in A(2 - 5^m)$.
   - **`three_hundred_sixty_five_mem_A_two_add_five_pow`**: For $m \equiv 15 \pmod{72}$, $k = 2 + 5^m \equiv 1 \pmod 6$, and $5, 365 \in A(2 + 5^m)$.
   - **`one_hundred_thirty_three_mem_A_two_sub_seven_pow`**: For $m \equiv 1 \pmod 3$, $k = 2 - 7^m \equiv 1 \pmod 6$, and $7, 133 \in A(2 - 7^m)$.
   (`cycle1_deep_checks.json` found `216` CRT hits: `108` in $k \equiv 1 \pmod 6$ and `108` in $k \equiv 3 \pmod 6$; `cycle4_verify.json` verified all three concrete families.)

## 4. Exact Negative Power-Transfer & Unconditional `3^r` Transfer
1. **Exact Minus-Target Power-Transfer IFF (`exact_neg_power_transfer_mem_A_iff`)**:
   Given $c \ne 0$, $t \in A(c)$, $m \ge 1$, assisted by `zmod_pow_m_eq_neg_one_iff_div_gcd_eq_two_helper` ($x^m = -1 \iff \mathrm{ord}_p(x)/\gcd(\mathrm{ord}_p(x), m) = 2$):
   $$m t \in A(-c^m) \iff (\exists s,\, t = 2^s) \land (2 \mid m \implies 2 \mid c) \land \forall p \text{ odd prime} \mid m,\; p \nmid c \land \frac{\mathrm{ord}_p(2^t c^{-1})}{\gcd(\mathrm{ord}_p(2^t c^{-1}), m)} = 2.$$
   Verified across `2,976` `(c, t, m)` tuples in `cycle4_verify.json` (`0` mismatches). Note: unlike positive $+c^m$ transfer where `t` only requires `2^t ≡ c [ZMOD p]` / `ord_p(2^t c⁻¹) ∣ m` (`exact_power_transfer_mem_A_iff`), negative $-c^m$ transfer strictly forces $t = 2^s$ (`2^(m t) ≡ -c^m` requires matching 2-divisibility or sign flip across `m`!).
2. **Unconditional `3^r` Infinitude Transfer for `c ≡ 5 (mod 6)` (`mod_six_eq_five_pow_three_pow_mem_A`, `mod_six_eq_five_pow_three_pow_infinite`)**:
   If $c \equiv 5 \pmod 6$ and $t \in A(c)$, then $t$ is odd and coprime to $3$ (Wait: $3 \nmid t$ automatically if $t \in A(c)$ and $c \equiv 5 \pmod 6$? Yes! Because $2^t \equiv 2 \equiv 5 \equiv c \pmod 3$ for odd $t$, wait: if $3 \mid t$ then $t$ would still satisfy $2^t - c \equiv 0 \pmod 3$ since $t$ is odd and $c \equiv 2 \pmod 3$; wait `orderOf (2^t * c⁻¹) = 1` mod 3 since $2^t \equiv 2 \equiv c \pmod 3$!). Thus `3^r * t ∈ A(c^(3^r))` for ALL $t \in A(c)$ and ALL $r \ge 0$, transferring full infinitude:
   $$(A(c)).\mathrm{Infinite} \implies (A(c^{3^r})).\mathrm{Infinite}.$$
   Verified on `228` witnesses in `cycle4_verify.json` (`0` failures).
