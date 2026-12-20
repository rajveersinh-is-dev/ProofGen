"""Run MathMind MCP baseline analysis for OEIS A109905 over stdio JSON-RPC.

Calls only sanctioned non-experimental reasoning operators:
- resources/read: mathmind://operators/catalog
- resources/read: mathmind://knowledge/tiers
- tools/call: analyze_structure on k*(n-k)+1
- tools/call: search_representations on k*(n-k)+1 (factored, expanded, quadratic, centered)
- tools/call: generate_intermediate_lemmas on the structural propositions
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

EXE = r"C:\Users\davea\OneDrive\Desktop\MathMind\rust\target\release\mathmind-mcp.exe"
DB = r"C:\Users\davea\OneDrive\Desktop\MathMind\data\a109905.db"
OUT = Path(r"c:\Users\davea\OneDrive\Desktop\ProofGen\findings\a109905\mathmind_baseline.json")


class McpStdio:
    def __init__(self, exe: str, db: str) -> None:
        self.proc = subprocess.Popen(
            [exe, "--db-path", db, "--transport", "stdio"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
        )
        self._id = 0

    def request(self, method: str, params: dict | None = None) -> dict:
        self._id += 1
        msg = {"jsonrpc": "2.0", "id": self._id, "method": method}
        if params is not None:
            msg["params"] = params
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(json.dumps(msg) + "\n")
        self.proc.stdin.flush()
        while True:
            line = self.proc.stdout.readline()
            if not line:
                stderr = self.proc.stderr.read() if self.proc.stderr else ""
                raise RuntimeError(f"EOF from mathmind-mcp. stderr={stderr}")
            data = json.loads(line)
            if data.get("id") == self._id:
                return data

    def notify(self, method: str, params: dict | None = None) -> None:
        msg = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        assert self.proc.stdin is not None
        self.proc.stdin.write(json.dumps(msg) + "\n")
        self.proc.stdin.flush()

    def close(self) -> None:
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.terminate()
        self.proc.wait(timeout=5)


def main() -> int:
    OUT.parent.mkdir(parents=True, exist_ok=True)
    client = McpStdio(EXE, DB)
    try:
        init = client.request(
            "initialize",
            {
                "protocolVersion": "2025-03-26",
                "capabilities": {},
                "clientInfo": {"name": "proofgen-a109905", "version": "0.1.0"},
            },
        )
        client.notify("notifications/initialized")
        tools = client.request("tools/list")
        resources = client.request("resources/list")
        catalog = client.request("resources/read", {"uri": "mathmind://operators/catalog"})
        tiers = client.request("resources/read", {"uri": "mathmind://knowledge/tiers"})

        struct_res = client.request(
            "tools/call",
            {
                "name": "analyze_structure",
                "arguments": {
                    "expression": "k*(n - k) + 1",
                    "compare_with": "(n^2 + 4 - (n - 2*k)^2)/4",
                    "domain": "expression",
                },
            },
        )
        repr_res = client.request(
            "tools/call",
            {
                "name": "search_representations",
                "arguments": {
                    "expression": "k*(n - k) + 1",
                    "domain": "expression",
                    "max_depth": 3,
                    "target_forms": [
                        "factored",
                        "expanded",
                        "quadratic",
                        "centered",
                        "polynomial",
                    ],
                },
            },
        )
        lemmas_res = client.request(
            "tools/call",
            {
                "name": "generate_intermediate_lemmas",
                "arguments": {
                    "target_statement": (
                        "For n >= 1, a(n) = 0 iff for all k in [1, floor(n/2)], "
                        "P_n(k) = k*(n-k) + 1 is not prime; moreover 4*P_n(k) = n^2 + 4 - (n-2k)^2, "
                        "if p is prime and p | n and k^2 ≡ 1 (mod p) then p | P_n(k), "
                        "and if n is prime then P_n(1) = n is prime so a(n) > 0."
                    ),
                    "assumptions": [
                        "n >= 1 is a positive integer",
                        "P_n(k) = k*(n - k) + 1 for integer k with 1 <= k <= floor(n/2)",
                        "a(n) = sup { P_n(k) : 1 <= k <= floor(n/2), Prime(P_n(k)) } with sup empty = 0",
                    ],
                    "domain": "expression",
                    "max_lemmas": 10,
                },
            },
        )
        out = {
            "server_info": init.get("result", {}).get("serverInfo"),
            "tool_names": [t["name"] for t in tools.get("result", {}).get("tools", [])],
            "resource_uris": [r["uri"] for r in resources.get("result", {}).get("resources", [])],
            "operators_catalog": catalog.get("result"),
            "knowledge_tiers": tiers.get("result"),
            "analyze_structure": struct_res.get("result"),
            "search_representations": repr_res.get("result"),
            "generate_intermediate_lemmas": lemmas_res.get("result"),
        }
        OUT.write_text(json.dumps(out, indent=2), encoding="utf-8")
        print(f"OK tools={len(out['tool_names'])} resources={len(out['resource_uris'])} saved={OUT}")
        return 0
    finally:
        client.close()


if __name__ == "__main__":
    sys.exit(main())
