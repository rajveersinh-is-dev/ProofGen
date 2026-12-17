# Track 2: Recursive Constructions & Stronger Invariants

## 1. Coupled Invariant for $k = -2$ (`KNOWN` & Verified)
- In *Mathematical Excalibur* Vol. 14 No. 2 (2009), Problem 323 proves $A(-2)$ is infinite via the coupled invariant:
  $$n \text{ even} \ \wedge\ n \mid 2^n + 2 \ \wedge\ n - 1 \mid 2^n + 1,$$
  preserved by $n \mapsto 2^n + 2$ from $n = 2 \mapsto 6 \mapsto 66 \mapsto 2^{66} + 2 \mapsto \cdots$.
- **Necessity of the coupled invariant (`COMPUTED` & Explained):** $n = 946 \in A(-2)$ fails $945 \mid 2^{946} + 1$ ($2^{946} \equiv 79 \pmod{945}$), and indeed $2^{946} + 2 \notin A(-2)$. Up to $2 \cdot 10^6$, only $\{2, 6, 66\}$ satisfy the coupled invariant.

## 2. Systematic Search for Other Recursive Maps (`REFUTED` beyond $k = -2, -1, 2$)
- $k = 2$: $n \mapsto 2^n - 1$ preserves $n \in A(2)$ (`Alekseyev` special case $c = 2, r = 0$).
- $k = -1$: $n \mapsto 3n$ preserves $3^{m+1} \mid 2^{3^m} + 1$.
- $k = -6, -10$: Although $2 \mapsto 10 \mapsto 1030 \in A(-6)$ and $2 \mapsto 14 \mapsto 16394 \in A(-10)$, direct computation shows $2^{1030} + 6 \notin A(-6)$ and $2^{16394} + 10 \notin A(-10)$.
- **Alekseyev Map Audit:** $n \in A(c) \implies m = 2^r(2^n - 1) \in A(2^{2^r(c-1)})$ ($c \ge 2$ or $r = 0, c = 1$). Because the output target $2^{2^r(c-1)}$ is always a power of $2$, this map does not produce any new fixed $k \notin \{2^i\}$ even starting from hypothetical infinite sets $A(c)$ ($c \ge 2$).
