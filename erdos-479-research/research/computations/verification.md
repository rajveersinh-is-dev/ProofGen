# Computational Verification Log

## Execution Environment
- **OS:** Windows 11 Home (Build 22621)
- **Python:** Python 3.15.2 (standard library only; exact arbitrary-precision `int` arithmetic and `pow(2, n, n)`)
- **Hardware:** 12 logical processors, 16,111 MB RAM

## Scripts & Reproducible Results

1. `scripts/extract_links.py`
   - **Purpose:** Extract primary reference URLs from `research/erdos479_forum.html`.
   - **Command:** `python erdos-479-research/research/computations/scripts/extract_links.py`
   - **Verified Outputs:** Tang's GitHub PDF/LaTeX URL, OEIS Wiki `2^n mod n`, OEIS sequence links.

2. `scripts/baseline_scan.py`
   - **Purpose:** Deterministic exhaustive scan of $n \in [1, 200{,}000]$ for all $k \in [-30, 30] \setminus \{1\}$, exact prime factorizations, and multiplicative orders.
   - **Command:** `python erdos-479-research/research/computations/scripts/baseline_scan.py`
   - **Parameters:** `N_MAX = 200000`, `k in [-30, 30] \ {1}`, runtime `0.62s`.
   - **Output:** `results/baseline_scan.json`.
   - **Key Verified Observation:** Only $k = 3$ has no solution $1 < n \le 200{,}000$.

3. `scripts/explore_patterns.py`
   - **Purpose:** Exhaustive scan up to $N_{\max} = 500{,}000$ for 14 representative open $k$ values, tracking maximum $p$-adic valuations and single-prime adjoining hits ($p < 100{,}000$).
   - **Command:** `python erdos-479-research/research/computations/scripts/explore_patterns.py`
   - **Output:** `results/explore_patterns.json`.
   - **Key Verified Observations:** Confirmed dead-end solutions ($k=5, n=3$; $k=6, n=2$; $k=7, n=5, 25$; $k=9, n=7$ where $2^7 - 9 = 7 \cdot 17$ fails $17 \equiv 1 \pmod 3$).

4. **Inline Exact Verification Checks (Session Logs)**
   - Verified $m = 2^{66} + 2 \in A(-2)$ and $n = 946 \in A(-2)$ fails $2^{946} + 2 \in A(-2)$ (because $945 \nmid 2^{946} + 1$).
   - Verified $m = 2^{1030} + 6 \notin A(-6)$ and $m = 2^{16394} + 10 \notin A(-10)$ (refuting $n \mapsto 2^n - k$ closure for $k = -6, -10$).
   - Verified $4700063497 = 19 \cdot 47 \cdot 5263229 \in A(3)$.
   - Verified $p^e \mid k^{p-1} - 1$ (odd $p$) and $2^e \mid k$ ($p = 2$) across every solution in `baseline_scan.json` ($k \notin \{-1, 0, 1\}$).
