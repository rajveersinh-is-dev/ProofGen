Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a complete, crystal-clear proof of the **multi-block Brun lower-bound Möbius inequality** AND its exact `V(z_j)` cancellation for Project A109905 Wave 12 Agent 1:
Let `P_1, ..., P_J` be pairwise disjoint finite sets of primes, `P = bigcup_{j=1}^J P_j`, and for each subset `S ⊆ P` write `S_j = S ∩ P_j` and `s_j(S) = ∑_{i=1}^j |S_i|` (with `s_0 = 0`, `t_0 = -1`).
Fix `b ≥ 1` and set `t_j = 2b - 1 + 2(j - 1)` for `j = 1, ..., J` (odd, strictly increasing by 2).
Define `χ⁻(T) := ∀ j ∈ {1..J}, s_j(T) ≤ t_j`.
1. Prove rigorously (by partitioning `{T ⊆ S : ¬ χ⁻(T)}` by its UNIQUE *first failing index* `j ∈ {1..J}`):
     `∑_{T ⊆ S, χ⁻(T)} (-1)^{|T|} = 1_{S = ∅} - ∑_{j=1}^J ∑_{T ∈ F_j(S)} (-1)^{|T|}`,
   where `F_j(S) = {T ⊆ S : (∀ i < j, s_i(T) ≤ t_i) ∧ s_j(T) ≥ t_j + 1}`.
2. For each `j`, split `T = A ⊔ B ⊔ C` with `A ⊆ S_{<j}`, `B ⊆ S_j`, `C ⊆ S_{>j}`:
   - `∑_{C ⊆ S_{>j}} (-1)^{|C|} = 1_{S_{>j} = ∅}` (which is `≥ 0`!).
   - For fixed `A` with `s_{j-1}(A) ≤ t_{j-1}`, put `K = t_j + 1 - s_{j-1}(A)`. Check `K ≥ (t_j + 1) - t_{j-1} = 2 ≥ 1`!
   - By `brun_single_block_mobius_nonneg` (already Lean-verified!), `∑_{B ⊆ S_j, |B| ≥ K} (-1)^{|B| - K} ≥ 0`.
   - Since `(-1)^{|A| + |B|} = (-1)^{|A| + K} · (-1)^{|B| - K} = (-1)^{t_j + 1} · (-1)^{|B| - K} = +(-1)^{|B| - K}`, every inner sum is `≥ 0`!
   - Therefore `∑_{T ∈ F_j(S)} (-1)^{|T|} ≥ 0` for all `j`, hence `∑_{T ⊆ S, χ⁻(T)} (-1)^{|T|} ≤ 1_{S = ∅}`!
3. Apply the EXACT same `F_j(P)` partition to weighted products `w(T) = ∏_{q ∈ T} p_q` (`p_q ∈ [0, 1)`):
   show `∑_{C ⊆ P_{>j}} (-1)^{|C|} w(C) = ∏_{q ∈ P_{>j}} (1 - p_q) = V(z_j)`,
   and check the exact sign + bound on `∑_{B ⊆ P_j, |B| ≥ K} (-1)^{|B| - K} w(B)`!
   (Wait: check carefully! For `A`, we have `(-1)^{|A|}` inside `∑_A`, so we take absolute value `|∑_A (-1)^{|A|} w(A) · (∑_{|B|≥K} ...)| ≤ ∑_A w(A) · (X_j^K / K!)` — check that `|∑_{|B|≥K} (-1)^{|B|-K} w(B)| ≤ ∑_{|B|=K} w(B) ≤ X_j^K / K!` holds for ALL `p_q ∈ [0, 1)`!)
End with a 3-line summary.