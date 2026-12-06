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

## Phase 3 Computational Verification (`phase3_scripts/`)

4. `phase3_scripts/phase3_cycle1_probes.py`
   - **Purpose:** Verify $2^s p q \in A_{=2}(2^{2^s})$ across $s \in \{0,1,2,3\}$ and $\ell \in \{7,11,13\}$; scan 2-prime bypasses ($p_1 < p_2 \le 800$) and solution order distributions for $k \in \{-4, -3, 3, 5, 6, 9, 10, 12\}$ up to $N = 300{,}000$.
   - **Output:** `phase3_results/cycle1_probes.json` (100% pass on Aurifeuillean checks; isolated $4 \cdot 13 \cdot 41$, $4 \cdot 37 \cdot 293$, $4 \cdot 109 \cdot 113 \in A(-4)$ and $4 \cdot 5 \cdot 37 \cdot 109 \in A(-4)$).

5. `phase3_scripts/phase3_cycle2_probes.py`
   - **Purpose:** Exhaustively test exact prime-power equivalence $p^e \mid 2^{M p^e} - k \iff p \mid 2^M - k \wedge p^e \mid k^{p-1} - 1$ over $p \in \{3,5,7,11,13\}$, $e \in \{1,2,3\}$, $M \in [1,9]$, $k \in [-30, 30]$; factor $k \in \{-2, 2^{15}, 2^6, 2^9\}$ solutions $\le 400{,}000$; search 2-prime bypasses up to $p \le 4000$.
   - **Output:** `phase3_results/cycle2_probes.json` (`pp_mismatches = 0`; confirmed `8188 = 4 * 23 * 89 ∈ A(2^{15})` via `4 ≡ 15 (mod 11)`).

6. Inline exact Python chain verification (`pow(2, n, n) == k % n`):
   - Verified $k = -5$: $1, 7, 133, 1484413, 676333 \in A(-5)$; $k = 12$: $5, 4031785, 167716 \in A(12)$; $k = -6$: $2, 10, 1030 \in A(-6)$.
