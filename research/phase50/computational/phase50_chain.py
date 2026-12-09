from math import gcd
from itertools import permutations

def adjoin_ok(k, n, q):
    if gcd(n, q) != 1:
        return False
    if pow(k, q, n) != k % n:
        return False
    if pow(2, n * q, q) != k % q:
        return False
    return pow(2, n * q, n * q) == k % (n * q)

k, n = -34, 273
qs = [5748074953, 33438778613, 144618330954496612509108069285391155574732420854132676810229]

print('single adjoins from 273:')
for q in qs:
    print(f'  q={q}: {adjoin_ok(k, n, q)}')

print('combined m=q1*q2*q3 from 273:', adjoin_ok(k, n, qs[0] * qs[1] * qs[2]))

print('sequential chains (permutations):')
for perm in permutations(qs):
    cur = n
    ok = True
    for q in perm:
        if not adjoin_ok(k, cur, q):
            ok = False
            break
        cur = cur * q
    print(f'  order {[str(q)[:12] for q in perm]}: {ok} final={cur if ok else "-"}')

print('\npairwise combined from 273:')
print('  q1*q2:', adjoin_ok(k, n, qs[0] * qs[1]))
print('  q1*q3:', adjoin_ok(k, n, qs[0] * qs[2]))
print('  q2*q3:', adjoin_ok(k, n, qs[1] * qs[2]))

# k=-26: factors 5,5,q from cofactor of 2^150+26; test combined with 5s disqualified singly?
print('\nk=-26 from 150:')
q26 = 3171661539346577513462857709887766969739437
print('  q:', adjoin_ok(-26, 150, q26))
print('  q*5:', adjoin_ok(-26, 150, q26 * 5), '(5 | 150, expect False)')

print('\nk=-10 from 261:')
q10 = 7098365623743521558533087203597726151924596761112065228472495571366322123521
print('  q:', adjoin_ok(-10, 261, q10))
