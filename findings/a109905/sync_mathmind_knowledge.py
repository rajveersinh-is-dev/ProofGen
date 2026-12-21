"""Persist A109905 Waves 1-8 knowledge items into MathMind DB (a109905.db).

Respects MathMind's anti_conflation_policy strictly:
- VERIFIED_KNOWLEDGE requires a MathMind-native 4-stage VerificationArtifact ID,
  so ProofGen-verified theorems are stored under CANDIDATE_KNOWLEDGE with
  payload.proofgen_verified = True and full provenance (commit, theorem names,
  axiom audit).
- Refuted/flawed approaches are stored under REJECTED_OR_INVALID_RESULTS.
- Finite deterministic checks are stored under EXPERIMENTAL_EVIDENCE.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

EXE = r"C:\Users\davea\OneDrive\Desktop\MathMind\rust\target\release\mathmind-mcp.exe"
DB = r"C:\Users\davea\OneDrive\Desktop\MathMind\data\a109905.db"
OUT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen\findings\a109905\mathmind_sync_w8.json")


ITEMS = [
    {
        "title": "A109905 ProofGen Lean 4 Library (106 audited theorems)",
        "domain": "number_theory",
        "tier": "CANDIDATE_KNOWLEDGE",
        "verification_status": "CANDIDATE",
        "canonical_form": "-k^2 + k*n + 1",
        "structural_fingerprint": "61b5bae3239d4815a11fe69dd2e6f620f4708d6f11cc85e75442f9822273b399",
        "statement_text": (
            "106 theorems in ProofGen/A109905/ (Lean 4 v4.36.0 + Mathlib v4.36.0) "
            "verified by lake build ProofGen.A109905.Main (exit 0, 5915 jobs, 0 sorry) "
            "and #print axioms strictly [propext, Classical.choice, Quot.sound]. "
            "Covers Statement, BasicLemmas, Divisibility, Congruences, PrimeExistence, Covering."
        ),
        "payload": {"proofgen_verified": True, "commit": "bfb6bfc", "theorem_count": 106, "waves": "1-8"},
    },
    {
        "title": "Theorem PD-1D-BV: Unconditional Global Lower Density 1/4 = 25.0%",
        "domain": "number_theory",
        "tier": "CANDIDATE_KNOWLEDGE",
        "verification_status": "CANDIDATE",
        "statement_text": (
            "liminf_{X -> inf} #{n <= X : a(n) > 0} / X >= 1/4 (= 25.0%) unconditionally "
            "for ALL n <= X (even and odd), using k = P_r# * m <= (log X)^2, exact elimination "
            "k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2), 1D Selberg + Bombieri-Vinogradov "
            "(A = 28, B = B_0(28) + 2, z = X^{1/4}/(log X)^{B/2}), Paley-Zygmund, and r -> inf."
        ),
        "payload": {"proofgen_verified_backbone": ["paley_zygmund_card_biUnion_ge", "linear_form_elim", "gcd_linear_form_elim", "totient_primorial_mul_split", "pair_density_E_lt_nat"], "status": "PROVED_PROSE"},
    },
    {
        "title": "Theorem J2-Brun: Self-Contained g_2(M; A) << r^{11} (log r)^{14}",
        "domain": "number_theory",
        "tier": "CANDIDATE_KNOWLEDGE",
        "verification_status": "CANDIDATE",
        "statement_text": (
            "For odd squarefree M with r = omega(M) >= 2 and any A in Z, Brun's kappa = 2 "
            "combinatorial sieve with (b, delta) = (2, 0.25) gives E_bound = 0.0186 < 0.5 and "
            "s_0 = 10.04 < 11, yielding g_2(M; A) <= K r^{11} (log r)^{14} with zero numerical "
            "DHR root-finding. Cited DHR f_2(5) > 0 sharpens this to r^5 (log r)^8."
        ),
        "payload": {"status": "PROVED_PROSE", "wave": 8, "b": 2, "delta": 0.25, "s0": 10.04, "E_bound": 0.0186},
    },
    {
        "title": "Exact Survivor Theorem S(n) and Horn I-bis",
        "domain": "number_theory",
        "tier": "CANDIDATE_KNOWLEDGE",
        "verification_status": "CANDIDATE",
        "statement_text": (
            "|S(n)| = (N_n - 1 + 1_{4|n})/2 (Lean-verified surv_half_card_eq), zero set "
            "{1, 2, 3, 6} (surv_zero_small), N_n/n >= (C_2/2)(phi(n)/n)^2 (even) / C_2(phi(n)/n)^2 (odd). "
            "Horn I-bis: 2^{|Q_in|} 5^{|Q_ram|} <= N(N^2+4) (Lean-verified), forcing "
            "|Q_out| >> N^{1/5}/(log N)^{8/5} at CRT density ~ 2^{-r}."
        ),
        "payload": {"proofgen_verified": True, "theorems": ["surv_half_card_eq", "surv_zero_small", "surv_nonempty_of_four_dvd", "one_sub_two_div_eq", "horn_one_bis_combined_bound", "legendre_split_of_dvd_P"]},
    },
    {
        "title": "Post-BV Pair-Sieve Density Push (25.5%-29.27%)",
        "domain": "number_theory",
        "tier": "CANDIDATE_KNOWLEDGE",
        "verification_status": "CANDIDATE",
        "statement_text": (
            "Pan/Chen BV-only Buchstab (4 -> 3.917/3.56, 25.5%-28.1%) and Wu 2004 BFI level 4/7 "
            "(3.416 -> 29.27%) remain CANDIDATE / CITATION_GAP pending exact verification of "
            "well-factorable weight uniformity over |b| <= (log X)^6, k_1 <= (log X)^2."
        ),
        "payload": {"status": "CITATION_GAP", "wave": 8},
    },
    {
        "title": "Exact Selberg Slope and Euler Product Checks (Waves 4-8)",
        "domain": "number_theory",
        "tier": "EXPERIMENTAL_EVIDENCE",
        "verification_status": "EXPERIMENTAL",
        "statement_text": (
            "Deterministic Python/SymPy checks: E[S] = 1.943587 (zeta(2)zeta(3)/zeta(6)=1.943596), "
            "E[g] = 5.339105, Var = 1.413376, c_6/c_0 = 190/147 = 1.292517; "
            "Selberg slope (G(160k)-G(40k))/log 4 = 0.757718 vs 1/(2 C_2) = 0.757389; "
            "S(n) formula verified 2 <= n <= 300; K-splitting valuation verified N = 30, 54."
        ),
        "payload": {"waves": "4-8", "tool": "uv run --with sympy"},
    },
    {
        "title": "Refuted / Closed A109905 Approaches (Waves 1-8)",
        "domain": "number_theory",
        "tier": "REJECTED_OR_INVALID_RESULTS",
        "verification_status": "REFUTED",
        "statement_text": (
            "Refuted or blocked routes: all-Z covering congruences (Theorem C), polynomial/residue-class "
            "factorization (Thm 4.1 + corrected 4.3), singular-series suppression, naive Chebyshev on M_n, "
            "Kanold 3^r for Horn I, Brun pure sieve for g_2 (loglog z <= log s fails as r -> inf), "
            "bare 2nd-moment swap (28/27), 2*3^b simultaneous {5,7,11,13} immunity, Var = sqrt(2) coincidence, "
            "divisibility closure (6|210, 30|210, a(210)>0), GRH/EH/Cramer alone for all large N."
        ),
        "payload": {"waves": "1-8"},
    },
]


def main() -> int:
    proc = subprocess.Popen(
        [EXE, "--db-path", DB, "--transport", "stdio"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        bufsize=1,
    )
    req_id = 0

    def request(method: str, params: dict | None = None) -> dict:
        nonlocal req_id
        req_id += 1
        msg = {"jsonrpc": "2.0", "id": req_id, "method": method}
        if params is not None:
            msg["params"] = params
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write(json.dumps(msg) + "\n")
        proc.stdin.flush()
        while True:
            line = proc.stdout.readline()
            if not line:
                stderr = proc.stderr.read() if proc.stderr else ""
                raise RuntimeError(f"EOF from mathmind-mcp. stderr={stderr}")
            data = json.loads(line)
            if data.get("id") == req_id:
                return data

    try:
        request(
            "initialize",
            {
                "protocolVersion": "2025-03-26",
                "capabilities": {},
                "clientInfo": {"name": "proofgen-a109905-sync", "version": "0.1.0"},
            },
        )
        assert proc.stdin is not None
        proc.stdin.write(json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}) + "\n")
        proc.stdin.flush()
        results = []
        for item in ITEMS:
            item_args = dict(item, on_duplicate="create_version")
            res = request("tools/call", {"name": "knowledge_store", "arguments": item_args})
            ok = not res.get("result", {}).get("isError", False) and "error" not in res
            results.append({"title": item["title"], "tier": item["tier"], "ok": ok, "response": res})
        OUT.write_text(json.dumps(results, indent=2), encoding="utf-8")
        ok_count = sum(1 for r in results if r["ok"])
        print(f"MathMind sync: {ok_count}/{len(results)} stored -> {OUT}")
        return 0 if ok_count == len(results) else 1
    finally:
        if proc.stdin:
            proc.stdin.close()
        proc.terminate()
        proc.wait(timeout=5)


if __name__ == "__main__":
    sys.exit(main())
