Hunting a direct odd seed for Erdős 479 — inspecting the Phase 9 files and testing prime-power / CRT constructions against the $X(n)$ diagnostic.
Found the files under `ProofGen/Erdos479/` — $k=9,27,-29$ already have second witnesses there, but no infinitude. Now tracing $X(n)$, $K_{\rm remaining}$, and the transfer obstructions.
Prime powers look dead for every suggested $k_0$ (only $p\mid 2-k$ can occur, and valuation stays $1$). Checking the exact adjoining criteria before running searches.
The scan script seems to hang — checking its partial output to locate the stall, while continuing the theoretical analysis.
Baseline scan to $200{,}000$ already in repo: $A(3)\cap[1,200k]=\{1\}$, $A(5)$ has $19147=41\cdot467$, $A(-3)$ several $pq$'s. Reading the remaining candidate entries.
$T_k$ orbit already obstructed for prime images in repo. Searching prior agent reports for any odd-$k$ infinite family I might have missed.
Killed the hung processes (Pollard loop on prime powers). Rewriting with trial division and running the targeted computations: prime-power bounds, single-prime adjoining dead ends, $pq$ pair search, and $X(n)$ for witnesses.
