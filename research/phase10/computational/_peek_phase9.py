import json
import os

base = os.path.join("..", "..", "phase9", "computational")
for fn in ["reciprocal_pair_results.json", "reciprocal_pair_deep_30k.json",
           "fast_deep_search.json", "gap_search_60k.json"]:
    path = os.path.join(base, fn)
    try:
        d = json.load(open(path))
    except Exception as e:
        print(fn, "ERR", e)
        continue
    print("===", fn, type(d).__name__, list(d)[:8] if isinstance(d, dict) else len(d))
    s = json.dumps(d)
    key = '"6"'
    i = s.find(key)
    print(s[i:i+600] if i >= 0 else "no key 6")
