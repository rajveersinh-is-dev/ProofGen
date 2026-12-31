# Disproof of McKean's Conjecture 5.6 (Toda Primes & Bernoulli Denominators)

**Status: REFUTED (Unconditional).** Both parts of Conjecture 5.6 of Stephen McKean (*Toda primes*, arXiv:2511.19744v1, November 2025) are false:

- **Part (i)**: `(d, a, m) = (1410, 23, 47)` satisfies `F(1410) = 92 = 4 · 23` and `D(4324) = D(92) = 1410`, yet `T(23) = {3, 5, 47}` and `T(1081) = {3, 5} ≠ T(23)`.
- **Part (ii)**: `(d, a, m) = (690, 11, 5)` satisfies `F(690) = 44 = 4 · 11`, `D(44) = 690`, and `D(220) = 7590 ≠ 690`, yet `t(11) = 3` and `t(55) = 2 < 3` (refuting Part (ii) under both its literal reading and the stronger reading assuming `F(d) = 4a`).

## Artifacts

- [`mckean_toda.pdf`](mckean_toda.pdf) ([TeX source](mckean_toda.tex))
- [`../../ProofGen/McKeanToda/Main.lean`](../../ProofGen/McKeanToda/Main.lean)
