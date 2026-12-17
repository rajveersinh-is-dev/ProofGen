import sys
sys.path.insert(0, 'erdos-479-research/research/computations/phase6_scripts')
from trackD_expFamAP_search import good_divisors
for k in [2,-1]:
    print('k=',k)
    for s in range(2,61):
        g = good_divisors(k,s)
        if g:
            mx = max(Q for Q,_ in g)
            primes = [Q for Q,w in g if w==1]
            print(f" s={s} ngood={len(g)} maxQ={mx} (bits {mx.bit_length()}) prime_good_max={max(primes) if primes else None} examples={g[:8]}")
        else:
            print(f" s={s} ngood=0")
