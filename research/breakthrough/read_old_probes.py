import json, pathlib
root=pathlib.Path(__file__).resolve().parents[2]
for name,path in [("phase36","research/phase36/computational/phase36_comp_probe.json"),
                  ("phase37","research/phase37/computational/phase37_sharp_probe.json")]:
    p=root/path
    if not p.exists(): print(name,"missing",list((root/"research").glob("phase3*/computational/*.json"))[:5]); continue
    d=json.load(open(p))
    print("==",name, list(d.keys())[:10])
    if name=="phase36":
        for k,dat in d.get("ks",{}).items():
            print(k, dat.get("n_adm"), dat.get("n_complete"), dat.get("agg"))
        print("validations", d.get("validations"))
    else:
        for k,dat in d.get("ks",{}).items():
            print(k, "C_trunc", dat.get("C_trunc_dmax_sizes234"), "pool", dat.get("pool_total"),
                  "smallq", dat.get("smallq_census",{}).get("exact_sharp_pairs_smallq"), dat.get("smallq_census",{}).get("exact_sharp_triples_smallq"),
                  "subsets", [(s.get("size"),s.get("n_sharp"),s.get("n_sharp_compat"),s.get("w_sharp_compat")) for s in dat.get("subsets",[])])
        print("synthetic", [(r["label"],r["CompositeSharp_direct"],r["naive_ord_r_divides"]) for r in d.get("synthetic_validations",[])])
