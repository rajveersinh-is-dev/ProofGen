import sys
sys.path.insert(0, 'erdos-479-research/research/computations/phase6_scripts')
from trackD_expFamAP_search import good_divisors
for s in [81, 171, 55, 495, 63, 99, 117, 243]:
    g = good_divisors(-1, s)
    if g:
        mx = max(Q for Q,_ in g)
        print(f"s={s} ngood={len(g)} maxQbits={mx.bit_length()} maxQ={mx if mx.bit_length()<80 else str(mx)[:40]+'...'}")
        print("  small:", g[:12])
    else:
        print(f"s={s} ngood=0")
