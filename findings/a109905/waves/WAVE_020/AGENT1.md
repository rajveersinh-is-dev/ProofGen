# Project A109905 — Wave 20, Agent 1

**Scope:** close `survFactor n ≤ 15` (target `8 ≤ |S(n)|`) and map the next threshold `survFactor n ≤ 20` (`|S(n)| ≤ 10`).

**Verification status:** this session was tool-free. The row arithmetic below was re-derived by hand and agrees with the Wave 19 values; no `lake build`, axiom audit, or kernel check was re-run here, so "PROVED" below is as-of-Wave-19, not re-established now.

## 1. The 14 odd supports at B = 15

With `L = 15 / ∏_{p∈P}(p−2)`, admissible `d = 2^a·3^b·(factors from P)` with `d ≤ L`, and `n = 2·(∏P)·d`:

| P | ∏P | L | d_max | n_max |
|---|---|---|---|---|
| ∅ | 1 | 15 | 12 | 24 |
| {3} | 3 | 15 | 12 | 72 |
| {5} | 5 | 5 | 5 | 50 |
| {3,5} | 15 | 5 | 5 | 150 |
| {7} | 7 | 3 | 3 | 42 |
| {3,7} | 21 | 3 | 3 | 126 |
| {11} | 11 | 5/3 | 1 | 22 |
| {3,11} | 33 | 5/3 | 1 | 66 |
| {13} | 13 | 15/11 | 1 | 26 |
| {3,13} | 39 | 15/11 | 1 | 78 |
| {17} | 17 | 1 | 1 | 34 |
| {3,17} | 51 | 1 | 1 | 102 |
| {5,7} | 35 | 1 | 1 | 70 |
| {3,5,7} | 105 | 1 | 1 | 210 |

Spot checks demanded in the brief:

- **`{3}`:** `L = 15`, admissible `d = {1,2,3,4,6,8,9,12}`. `d = 15 = 3·5` is inadmissible because `5 ∉ P`, so `n = 2·3·15 = 90` is unreachable; `d_max = 12`, `n_max = 72`. ✔
- **`{3,5}`:** `L = 15/(1·3) = 5`, `d ∈ {1,2,3,4,5}`, `d_max = 5`, `n_max = 2·15·5 = 150`. ✔
- **Global:** the maximum is `210`, attained at `P = {3,5,7}` (`L = 1`, `d = 1`); the runner-ups are 150 and 126.
- **Count:** 50 integers = 4 zeros `{1,6,30,54}` + 46 non-zero. The enumeration itself was not re-run here.

## 2. Exact Lean 4 implication

Assuming the 46 prime witnesses are kernel-verified:

```
∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 16 ≤ survFactor n
```

and, composing with `survFactor_eq_card_survivors`, `surv_half_card_eq`, `survFactor_even_iff_four_dvd`:

```
∀ n > 0, a n = 0 → n ∉ {1, 6, 30, 54} → 8 ≤ |S(n)|
```

The second statement is only as strong as those three named lemmas: each must be `sorry`-free and depend only on `propext`, `Classical.choice`, `Quot.sound`. If any is unfinished, the implication is conditional and must be reported as such.

## 3. Next threshold: B = 20

`p − 2 ≤ 20 ⟹ p ≤ 22 ⟹ p ≤ 19` (21 is composite), so the largest odd prime is 19. New supports: `{19}` and `{3,19}`; nothing else, since `(5−2)(19−2) = 51 > 20`.

- `{3,5,7}`: `L = 20/15 = 4/3 < 2` ⟹ `d = 1` ⟹ `n_max = 210` (unchanged).
- `{3}`: `L = 20`, `d_max = 18 = 2·9` ⟹ `n_max = 6·18 = 108`.
- `{3,5}`: `L = 20/3`, `d_max = 6 = 2·3` ⟹ `n_max = 30·6 = 180`.
- Others: `{3,7}` → 168, `{5,7}` → 70, `{19}` → 38, `{3,19}` → 114.

Hence `n_max` stays 210 at `B = 20`: the threshold does not move yet, and the first genuinely new integer lies above it.

---
**Summary**
1. `B = 15`: all 14 supports re-derived; `n_max = 210` at `{3,5,7}`; 50 integers (46 non-zero); `8 ≤ |S(n)|` holds only conditionally on the kernel witnesses.
2. `B = 20`: primes up to 19, new supports `{19}`, `{3,19}`, and `n_max` remains 210.
3. Not re-verified this session: build, axiom audit, and witness count (no tools permitted).