"""Phase 130 independent JSON verification suite (post-run).

Recomputes from signed_equid130.json alone: included products == 4^p-k,
sympy.isprime on distinct factors, omega/nu/main_p (Fractions), checkpoint
counts/sums/excluded lists, complete prefixes, Gate G130 re-application,
and Phase125 included-record agreement. Run from repo root:
    python -u research/phase130/computational/phase130_verify_suite.py
Exit 0 with 'PROBLEMS: [] count 0' on the recorded run.
"""
import json, math
from fractions import Fraction
from pathlib import Path

base = Path("research/phase130/computational")
data = json.loads((base / "signed_equid130.json").read_text())
p125 = json.loads(Path("research/phase125/computational/signed_equid_evidence.json").read_text())
print("json_bytes", (base / "signed_equid130.json").stat().st_size)
print("run_info", json.dumps({k: data["run_info"][k] for k in
      ["runtime_seconds", "inconsistencies", "parent_verified_included_count", "phase_times_seconds"]}))
print("crosscheck", data["run_info"]["crosscheck_phase125"]["checked_included"],
      "mismatches:", data["run_info"]["crosscheck_phase125"]["mismatches"],
      "adm_match:", data["run_info"]["crosscheck_phase125"]["adm_sets_le800_match"])

from sympy.ntheory.generate import isprime as sym_isprime

def prod(xs):
    o = 1
    for x in xs: o *= x
    return o

problems = []
stats = {}
for ks, per in data["per_k"].items():
    k = int(ks)
    recs = per["adm_rec_by_p"]
    ps = [r["p"] for r in recs]
    assert ps == sorted(ps) and len(ps) == len(set(ps)), (k, "p list")
    inc = [r for r in recs if r["status"] == "included"]
    exc = [r for r in recs if r["status"] != "included"]
    # included verification
    nusum = 0; main = Fraction(0)
    for r in inc:
        N = 4 ** r["p"] - k
        facs = [int(x) for x in r["factored"]]
        if prod(facs) != N: problems.append((k, r["p"], "product"))
        for f in set(facs):
            if N % f or not sym_isprime(f): problems.append((k, r["p"], f"factor {f}"))
        big = sorted({q for q in facs if q > r["p"] and r["d"] % q != 0})
        hits = [q for q in big if q % r["d"] == r["a"]]
        if len(big) != r["omega"] or len(hits) != r["nu"]: problems.append((k, r["p"], "omega/nu"))
        if [str(q) for q in hits] != r["hit_primes"]: problems.append((k, r["p"], "hits"))
        if Fraction(len(big), r["phi_d"]) != Fraction(r["main_p_fraction"]): problems.append((k, r["p"], "mainfrac"))
        nusum += r["nu"]; main += Fraction(len(big), r["phi_d"])
    # checkpoints recompute
    for cp in per["checkpoints"]:
        adm_le = [r for r in recs if r["p"] <= cp["X"]]
        inc_le = [r for r in adm_le if r["status"] == "included"]
        ns = sum(r["nu"] for r in inc_le)
        mf = sum((Fraction(r["main_p_fraction"]) for r in inc_le), Fraction(0))
        if len(adm_le) != cp["adm_total_le_X"] or len(inc_le) != cp["included_count"]:
            problems.append((k, cp["X"], "counts"))
        if ns != cp["nuSum_restricted"] or mf != Fraction(cp["main_R_fraction"]):
            problems.append((k, cp["X"], "sums"))
        if cp["excluded_ps"] != [r["p"] for r in adm_le if r["status"] != "included"]:
            problems.append((k, cp["X"], "excluded list"))
    # prefix recompute
    pref = []
    for r in recs:
        if r["status"] == "included": pref.append(r)
        else: break
    pmain = sum((Fraction(r["main_p_fraction"]) for r in pref), Fraction(0))
    pnu = sum(r["nu"] for r in pref)
    cpref = per["complete_prefix"]
    if cpref["count"] != len(pref) or Fraction(cpref["main_fraction"]) != pmain or cpref["nuSum"] != pnu:
        problems.append((k, "prefix"))
    # gate re-apply
    large = [c for c in per["checkpoints"] if c["X"] >= 1000 and c["main_R"] > 0]
    pratio = Fraction(pnu, 1) / pmain if pmain > 0 else None
    supp = bool(pmain >= 5 and pratio is not None and pratio >= Fraction(1, 2) and large
                and all(c["ratio"] is not None and c["ratio"] >= 0.5 for c in large))
    hc = [c for c in per["checkpoints"] if c["completeness"] >= 0.90 and c["main_R"] >= 10.0]
    host = bool(len(hc) >= 2 and all(c["ratio"] is not None and c["ratio"] <= 0.1 for c in hc)
                and all(hc[i]["ratio"] >= hc[i+1]["ratio"] for i in range(len(hc)-1)))
    verdict = "SUPPORTIVE" if supp else ("HOSTILE" if host else "INCONCLUSIVE")
    if verdict != per["gate_G130"]["verdict"]: problems.append((k, "gate", verdict, per["gate_G130"]["verdict"]))
    # ECM stats
    ecm_attempts = sum(r["ecm_attempts"] for r in recs)
    ecm_seconds = sum(r["ecm_seconds"] for r in recs)
    lvl_dist = {}
    multi_open = 0
    for r in exc:
        if len(r.get("open_cofactors", [])) > 1: multi_open += 1
        for oc in r.get("open_cofactors", []):
            lvl_dist[oc["level_reached"]] = lvl_dist.get(oc["level_reached"], 0) + 1
    stats[k] = dict(adm=len(recs), inc=len(inc), exc=len(exc), nusum_at_xmax=nusum,
                    main_at_xmax=str(main), float_main=float(main),
                    ecm_attempts=ecm_attempts, ecm_seconds=round(ecm_seconds, 1),
                    open_level_dist=lvl_dist, records_multi_open=multi_open,
                    prefix_count=len(pref), prefix_max_p=pref[-1]["p"] if pref else None,
                    prefix_main=str(pmain), prefix_ratio=str(pratio), verdict=verdict,
                    max_main_ge90cp=max([c["main_R"] for c in per["checkpoints"] if c["completeness"] >= 0.90], default=None))
    # phase125 crosscheck independent for k=6,10
    if ks in p125["per_k"]:
        mine = {r["p"]: r for r in recs}
        for r125 in p125["per_k"][ks]["adm_rec_by_p"]:
            if r125["status"] != "included": continue
            m = mine.get(r125["p"])
            if m is None or m["status"] != "included": problems.append((k, r125["p"], "p125 missing")); continue
            if sorted(set(int(x) for x in m["factored"])) != sorted(int(x) for x in r125["factored"]):
                problems.append((k, r125["p"], "p125 factored"))
            big = sorted({q for q in (int(x) for x in m["factored"]) if q > m["p"] and m["d"] % q != 0})
            if big != [int(x) for x in r125["big_primes"]]: problems.append((k, r125["p"], "p125 big"))
            if m["d"] != r125["d"] or m["a"] != r125["a"] or m["phi_d"] != r125["phi_d"]:
                problems.append((k, r125["p"], "p125 d/a/phi"))

print("PROBLEMS:", problems[:20], "count", len(problems))
for k, s in stats.items():
    print(f"k={k}:", json.dumps(s))
# ECM split evidence: hard records whose known_factors exceed phase125 quick_factors (k=6,10) / count for k=18
for ks in ("6", "10"):
    p125map = {r["p"]: r for r in p125["per_k"][ks]["adm_rec_by_p"]}
    grew = []
    for r in data["per_k"][ks]["adm_rec_by_p"]:
        if r["status"] == "included": continue
        old = p125map.get(r["p"])
        if old:
            if len(r.get("known_factors", [])) > len(old.get("quick_factors", [])):
                grew.append(r["p"])
    print(f"k={ks}: hard records with known_factors grown beyond Phase125 quick: {len(grew)} {grew[:20]}")
k18 = data["per_k"]["18"]["adm_rec_by_p"]
print("k=18 hard records with >1 known factor:", sum(1 for r in k18 if r["status"] != "included" and len(r.get("known_factors", [])) > 1))
print("k=18 included:", [(r["p"], r["omega"], r["nu"], r["main_p_fraction"]) for r in k18 if r["status"] == "included"])
for ks in ("6", "10"):
    print(f"k={ks} included:", [(r["p"], r["omega"], r["nu"]) for r in data["per_k"][ks]["adm_rec_by_p"] if r["status"] == "included"])
