# wave1_agent4_generalized_recurrences.md
Model: `opencode/flint-40b-free`

[0m
> build · flint-40b-free
I'll approach this as Agent 4: computational verification of the new candidate families, then the structural analysis. Let me start with systematic Python sweeps.
[0m$ [0mcat > /tmp/opencode/agent4_coupled.py <<'EOF'
print("=== COUPLED INVARIANTS: (a*n + b) | 2^n - d ===")
hits = []
for a in range(1, 13):
    for b in range(0, 25):
        for d in range(-40, 41):
            if d == 0: continue
            cnt = 0
            ex = None
            for n in range(2, 400):
                m = a*n + b
                if m <= 1: break
                if (pow(2, n, m) - d) % m == 0:
                    cnt += 1
                    ex = n
            if cnt > 0:
                hits.append((a,b,d,cnt,ex))
for h in hits:
    print(f"(a*n+b) with a={h[0]}, b={h[1]} : 2^n - {h[2]} : {h[3]} solutions, e.g. n={h[4]}")
EOF
python /tmp/opencode/agent4_coupled.py
At line:1 char:40
+ cat > /tmp/opencode/agent4_coupled.py <<'EOF'
+                                        ~
Missing file specification after redirection operator.
At line:1 char:39
+ cat > /tmp/opencode/agent4_coupled.py <<'EOF'
+                                       ~
The '<' operator is reserved for future use.
At line:1 char:40
+ cat > /tmp/opencode/agent4_coupled.py <<'EOF'
+                                        ~
The '<' operator is reserved for future use.
At line:4 char:4
+ for a in range(1, 13):
+    ~
Missing opening '(' after keyword 'for'.
At line:5 char:8
+     for b in range(0, 25):
+        ~
Missing opening '(' after keyword 'for'.
At line:6 char:12
+         for d in range(-40, 41):
+            ~
Missing opening '(' after keyword 'for'.
At line:7 char:15
+             if d == 0: continue
+               ~
Missing '(' after 'if' in if statement.
At line:10 char:16
+             for n in range(2, 400):
+                ~
Missing opening '(' after keyword 'for'.
At line:12 char:19
+                 if m <= 1: break
+                   ~
Missing '(' after 'if' in if statement.
At line:12 char:22
+                 if m <= 1: break
+                      ~
The '<' operator is reserved for future use.
Not all parse errors were reported.  Correct the reported errors and try again.
    + CategoryInfo          : ParserError: (:) [], ParentContainsErrorRecordException
    + FullyQualifiedErrorId : MissingFileSpecification
[0m$ [0mcat > /tmp/opencode/agent4_sweep.py <<'EOF'
from sympy import factorint

N = 20000  # sweep bound

def is_in_A(n, k):
    if n <= 1: return False
    return (pow(2, n, n) - k) % n == 0

def sweep(k, N=N):
    sols = []
    for n in range(2, N+1):
        if (pow(2, n, n) - k) % n == 0:
            sols.append(n)
    return sols

def desc(n, k):
    m = 0
    t = n
    while t % 2 == 0: m += 1; t //= 2
    f = factorint(n)
    odd_primes = sorted(p for p in f if p != 2)
    return f"n={n}=2^{m}*{'*'.join(str(p) for p in odd_primes) if odd_primes else '1'} omega_o={len(odd_primes)}"

print("=== FAMILY 1: k = 1 - 2^i (i>=2, excluding known -1) ===")
for i in range(2, 16):
    k = 1 - (1 << i)
    if k == -1: continue
    sols = sweep(k, 5000)
    print(f"k={k}: n in A(k) up to 5000 -> {sols[:10]}{'...' if len(sols)>10 else ''}")

print()
print("=== FAMILY 2: k = 2^i + 1 (i>=2) ===")
for i in range(2, 14):
    k = (1 << i) + 1
    sols = sweep(k, 5000)
    print(f"k={k}: n -> {sols[:10]}{'...' if len(sols)>10 else ''}")

print()
print("=== FAMILY 3: k = 2^a - 2^b (b>=1, a>b+1) and k = 2^a + 2^b ===")
seen = set()
for b in range(1, 5):
    for m in range(1, 6):
        k = (1 << (b+m)) - (1 << b)
        if k in seen or k in (0,2,-2): seen.add(k); continue
        seen.add(k)
        sols = sweep(k, 3000)
        print(f"k=2^{b+m}-2^{b}={k}: n -> {sols[:8]}{'...' if len(sols)>8 else ''}")
        k2 = (1 << (b+m)) + (1 << b)
        if k2 not in seen and abs(k2) > 3:
            seen.add(k2)
            sols = sweep(k2, 3000)
            print(f"k=2^{b+m}+2^{b}={k2}: n -> {sols[:8]}{'...' if len(sols)>8 else ''}")

print()
print("=== FAMILY 4: k = c*2^i, odd |c| >= 3 ===")
cands = []
for c in [3,5,7,9,11,13,15,17,21,25,27,33]:
    for i in range(0, 4):
        k = c * (1 << i)
        if k in (0,2,-2,3,-3): continue
        cands.append(k)
for k in sorted(set(cands)):
    sols = sweep(k, 3000)
    print(f"k={k}: n -> {sols[:8]}{'...' if len(sols)>8 else ''}")
EOF
python /tmp/opencode/agent4_sweep.py
At line:1 char:38
+ cat > /tmp/opencode/agent4_sweep.py <<'EOF'
+                                      ~
Missing file specification after redirection operator.
At line:1 char:37
+ cat > /tmp/opencode/agent4_sweep.py <<'EOF'
+                                     ~
The '<' operator is reserved for future use.
At line:1 char:38
+ cat > /tmp/opencode/agent4_sweep.py <<'EOF'
+                                      ~
The '<' operator is reserved for future use.
At line:2 char:1
+ from sympy import factorint
+ ~~~~
The 'from' keyword is not supported in this version of the language.
At line:6 char:14
+ def is_in_A(n, k):
+              ~
Missing argument in parameter list.
At line:7 char:7
+     if n <= 1: return False
+       ~
Missing '(' after 'if' in if statement.
At line:7 char:10
+     if n <= 1: return False
+          ~
The '<' operator is reserved for future use.
At line:8 char:19
+     return (pow(2, n, n) - k) % n == 0
+                   ~
Missing expression after ','.
At line:8 char:20
+     return (pow(2, n, n) - k) % n == 0
+                    ~
Unexpected token 'n' in expression or statement.
At line:8 char:19
+     return (pow(2, n, n) - k) % n == 0
+                   ~
Missing closing ')' in expression.
Not all parse errors were reported.  Correct the reported errors and try again.
    + CategoryInfo          : ParserError: (:) [], ParentContainsErrorRecordException
    + FullyQualifiedErrorId : MissingFileSpecification
> build · flint-40b-free
The heredoc got mangled by the shell wrapper. I'll use the write tool to create the scripts instead.
[0m← [0mWrite /tmp/opencode/agent4_coupled.py
Created file successfully: C:/tmp/opencode/agent4_coupled.py
[0m← [0mWrite /tmp/opencode/agent4_sweep.py
Created file successfully: C:/tmp/opencode/agent4_sweep.py
> build · flint-40b-free
[0m← [0mEdit /tmp/opencode/agent4_sweep.py
Index: C:/tmp/opencode/agent4_sweep.py
===================================================================
--- C:/tmp/opencode/agent4_sweep.py
+++ C:/tmp/opencode/agent4_sweep.py
@@ -62,11 +62,8 @@
     print(f"k={k}: n -> {sols[:8]}{'...' if len(sols)>8 else ''}")
 
 print()
 print("=== details of found solutions ===")
-for (k, n) in [(5,3), (3,4700063497)]:
-    pass
 for k in [5, -3, 9, 17, 33, 7, 11, 13, 15, 21, 25, 27, 35, -7, -9, -11]:
     sols = sweep(k, 3000)
     for n in sols:
         print(desc(n))
-EOF_MARKER_NOT_USED = None

> build · flint-40b-free
[0m$ [0mpython /tmp/opencode/agent4_sweep.py
Traceback (most recent call last):
  File "C:\tmp\opencode\agent4_sweep.py", line 1, in <module>
    from sympy import factorint
ModuleNotFoundError: No module named 'sympy'
[0m$ [0mpython /tmp/opencode/agent4_coupled.py
(a*n+b) with a=11, b=11 : 2^n - -36 : 1 solutions, e.g. n=3
(a*n+b) with a=11, b=11 : 2^n - -34 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=11 : 2^n - -29 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=11 : 2^n - -20 : 1 solutions, e.g. n=21
(a*n+b) with a=11, b=11 : 2^n - -13 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=11 : 2^n - -4 : 2 solutions, e.g. n=227
(a*n+b) with a=11, b=11 : 2^n - 1 : 16 solutions, e.g. n=330
(a*n+b) with a=11, b=11 : 2^n - 2 : 10 solutions, e.g. n=381
(a*n+b) with a=11, b=11 : 2^n - 4 : 8 solutions, e.g. n=392
(a*n+b) with a=11, b=11 : 2^n - 8 : 8 solutions, e.g. n=363
(a*n+b) with a=11, b=11 : 2^n - 16 : 10 solutions, e.g. n=364
(a*n+b) with a=11, b=11 : 2^n - 28 : 1 solutions, e.g. n=19
(a*n+b) with a=11, b=11 : 2^n - 30 : 1 solutions, e.g. n=13
(a*n+b) with a=11, b=11 : 2^n - 32 : 9 solutions, e.g. n=365
(a*n+b) with a=11, b=11 : 2^n - 37 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=11 : 2^n - 40 : 2 solutions, e.g. n=37
(a*n+b) with a=11, b=12 : 2^n - -40 : 1 solutions, e.g. n=4
(a*n+b) with a=11, b=12 : 2^n - -38 : 1 solutions, e.g. n=342
(a*n+b) with a=11, b=12 : 2^n - -37 : 1 solutions, e.g. n=3
(a*n+b) with a=11, b=12 : 2^n - -35 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=12 : 2^n - -33 : 1 solutions, e.g. n=77
(a*n+b) with a=11, b=12 : 2^n - -32 : 1 solutions, e.g. n=124
(a*n+b) with a=11, b=12 : 2^n - -30 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=12 : 2^n - -26 : 1 solutions, e.g. n=174
(a*n+b) with a=11, b=12 : 2^n - -23 : 1 solutions, e.g. n=13
(a*n+b) with a=11, b=12 : 2^n - -22 : 1 solutions, e.g. n=110
(a*n+b) with a=11, b=12 : 2^n - -16 : 1 solutions, e.g. n=394
(a*n+b) with a=11, b=12 : 2^n - -14 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=12 : 2^n - -12 : 1 solutions, e.g. n=46
(a*n+b) with a=11, b=12 : 2^n - -8 : 2 solutions, e.g. n=372
(a*n+b) with a=11, b=12 : 2^n - -2 : 1 solutions, e.g. n=379
(a*n+b) with a=11, b=12 : 2^n - 2 : 2 solutions, e.g. n=253
(a*n+b) with a=11, b=12 : 2^n - 4 : 3 solutions, e.g. n=218
(a*n+b) with a=11, b=12 : 2^n - 7 : 1 solutions, e.g. n=73
(a*n+b) with a=11, b=12 : 2^n - 8 : 4 solutions, e.g. n=339
(a*n+b) with a=11, b=12 : 2^n - 16 : 7 solutions, e.g. n=382
(a*n+b) with a=11, b=12 : 2^n - 23 : 1 solutions, e.g. n=15
(a*n+b) with a=11, b=12 : 2^n - 25 : 1 solutions, e.g. n=89
(a*n+b) with a=11, b=12 : 2^n - 28 : 1 solutions, e.g. n=40
(a*n+b) with a=11, b=12 : 2^n - 29 : 1 solutions, e.g. n=31
(a*n+b) with a=11, b=12 : 2^n - 32 : 6 solutions, e.g. n=213
(a*n+b) with a=11, b=12 : 2^n - 33 : 2 solutions, e.g. n=383
(a*n+b) with a=11, b=12 : 2^n - 34 : 1 solutions, e.g. n=78
(a*n+b) with a=11, b=12 : 2^n - 38 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=12 : 2^n - 39 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=13 : 2^n - -38 : 1 solutions, e.g. n=3
(a*n+b) with a=11, b=13 : 2^n - -36 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=13 : 2^n - -32 : 3 solutions, e.g. n=215
(a*n+b) with a=11, b=13 : 2^n - -31 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=13 : 2^n - -30 : 1 solutions, e.g. n=35
(a*n+b) with a=11, b=13 : 2^n - -28 : 1 solutions, e.g. n=21
(a*n+b) with a=11, b=13 : 2^n - -15 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=13 : 2^n - -7 : 1 solutions, e.g. n=116
(a*n+b) with a=11, b=13 : 2^n - -4 : 3 solutions, e.g. n=123
(a*n+b) with a=11, b=13 : 2^n - 1 : 1 solutions, e.g. n=312
(a*n+b) with a=11, b=13 : 2^n - 4 : 2 solutions, e.g. n=182
(a*n+b) with a=11, b=13 : 2^n - 8 : 2 solutions, e.g. n=45
(a*n+b) with a=11, b=13 : 2^n - 16 : 5 solutions, e.g. n=196
(a*n+b) with a=11, b=13 : 2^n - 18 : 2 solutions, e.g. n=87
(a*n+b) with a=11, b=13 : 2^n - 20 : 1 solutions, e.g. n=29
(a*n+b) with a=11, b=13 : 2^n - 23 : 1 solutions, e.g. n=258
(a*n+b) with a=11, b=13 : 2^n - 24 : 1 solutions, e.g. n=321
(a*n+b) with a=11, b=13 : 2^n - 32 : 4 solutions, e.g. n=65
(a*n+b) with a=11, b=13 : 2^n - 34 : 2 solutions, e.g. n=160
(a*n+b) with a=11, b=13 : 2^n - 36 : 2 solutions, e.g. n=114
(a*n+b) with a=11, b=13 : 2^n - 38 : 2 solutions, e.g. n=11
(a*n+b) with a=11, b=13 : 2^n - 39 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=13 : 2^n - 40 : 1 solutions, e.g. n=10
(a*n+b) with a=11, b=14 : 2^n - -40 : 1 solutions, e.g. n=83
(a*n+b) with a=11, b=14 : 2^n - -39 : 1 solutions, e.g. n=3
(a*n+b) with a=11, b=14 : 2^n - -37 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=14 : 2^n - -34 : 1 solutions, e.g. n=120
(a*n+b) with a=11, b=14 : 2^n - -33 : 1 solutions, e.g. n=175
(a*n+b) with a=11, b=14 : 2^n - -32 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=14 : 2^n - -31 : 1 solutions, e.g. n=119
(a*n+b) with a=11, b=14 : 2^n - -26 : 1 solutions, e.g. n=88
(a*n+b) with a=11, b=14 : 2^n - -20 : 1 solutions, e.g. n=162
(a*n+b) with a=11, b=14 : 2^n - -19 : 1 solutions, e.g. n=305
(a*n+b) with a=11, b=14 : 2^n - -16 : 2 solutions, e.g. n=46
(a*n+b) with a=11, b=14 : 2^n - -14 : 1 solutions, e.g. n=16
(a*n+b) with a=11, b=14 : 2^n - -13 : 1 solutions, e.g. n=29
(a*n+b) with a=11, b=14 : 2^n - -8 : 1 solutions, e.g. n=44
(a*n+b) with a=11, b=14 : 2^n - -5 : 1 solutions, e.g. n=57
(a*n+b) with a=11, b=14 : 2^n - -4 : 1 solutions, e.g. n=172
(a*n+b) with a=11, b=14 : 2^n - -1 : 1 solutions, e.g. n=247
(a*n+b) with a=11, b=14 : 2^n - 1 : 1 solutions, e.g. n=315
(a*n+b) with a=11, b=14 : 2^n - 2 : 3 solutions, e.g. n=241
(a*n+b) with a=11, b=14 : 2^n - 4 : 4 solutions, e.g. n=362
(a*n+b) with a=11, b=14 : 2^n - 8 : 3 solutions, e.g. n=111
(a*n+b) with a=11, b=14 : 2^n - 11 : 1 solutions, e.g. n=15
(a*n+b) with a=11, b=14 : 2^n - 15 : 1 solutions, e.g. n=19
(a*n+b) with a=11, b=14 : 2^n - 16 : 4 solutions, e.g. n=134
(a*n+b) with a=11, b=14 : 2^n - 17 : 1 solutions, e.g. n=333
(a*n+b) with a=11, b=14 : 2^n - 20 : 1 solutions, e.g. n=17
(a*n+b) with a=11, b=14 : 2^n - 22 : 1 solutions, e.g. n=20
(a*n+b) with a=11, b=14 : 2^n - 23 : 3 solutions, e.g. n=383
(a*n+b) with a=11, b=14 : 2^n - 28 : 1 solutions, e.g. n=13
(a*n+b) with a=11, b=14 : 2^n - 32 : 2 solutions, e.g. n=10
(a*n+b) with a=11, b=14 : 2^n - 36 : 1 solutions, e.g. n=244
(a*n+b) with a=11, b=14 : 2^n - 37 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=14 : 2^n - 40 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=15 : 2^n - -40 : 1 solutions, e.g. n=3
(a*n+b) with a=11, b=15 : 2^n - -38 : 2 solutions, e.g. n=318
(a*n+b) with a=11, b=15 : 2^n - -33 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=15 : 2^n - -32 : 1 solutions, e.g. n=35
(a*n+b) with a=11, b=15 : 2^n - -26 : 2 solutions, e.g. n=124
(a*n+b) with a=11, b=15 : 2^n - -24 : 1 solutions, e.g. n=13
(a*n+b) with a=11, b=15 : 2^n - -23 : 1 solutions, e.g. n=74
(a*n+b) with a=11, b=15 : 2^n - -20 : 2 solutions, e.g. n=29
(a*n+b) with a=11, b=15 : 2^n - -18 : 1 solutions, e.g. n=25
(a*n+b) with a=11, b=15 : 2^n - -17 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=15 : 2^n - -16 : 1 solutions, e.g. n=57
(a*n+b) with a=11, b=15 : 2^n - -14 : 1 solutions, e.g. n=149
(a*n+b) with a=11, b=15 : 2^n - -9 : 1 solutions, e.g. n=14
(a*n+b) with a=11, b=15 : 2^n - -8 : 1 solutions, e.g. n=49
(a*n+b) with a=11, b=15 : 2^n - -4 : 1 solutions, e.g. n=38
(a*n+b) with a=11, b=15 : 2^n - -2 : 1 solutions, e.g. n=121
(a*n+b) with a=11, b=15 : 2^n - 1 : 3 solutions, e.g. n=180
(a*n+b) with a=11, b=15 : 2^n - 2 : 1 solutions, e.g. n=21
(a*n+b) with a=11, b=15 : 2^n - 4 : 2 solutions, e.g. n=170
(a*n+b) with a=11, b=15 : 2^n - 6 : 2 solutions, e.g. n=53
(a*n+b) with a=11, b=15 : 2^n - 8 : 6 solutions, e.g. n=75
(a*n+b) with a=11, b=15 : 2^n - 9 : 1 solutions, e.g. n=166
(a*n+b) with a=11, b=15 : 2^n - 10 : 1 solutions, e.g. n=246
(a*n+b) with a=11, b=15 : 2^n - 11 : 1 solutions, e.g. n=26
(a*n+b) with a=11, b=15 : 2^n - 16 : 2 solutions, e.g. n=40
(a*n+b) with a=11, b=15 : 2^n - 18 : 1 solutions, e.g. n=136
(a*n+b) with a=11, b=15 : 2^n - 22 : 1 solutions, e.g. n=54
(a*n+b) with a=11, b=15 : 2^n - 23 : 1 solutions, e.g. n=16
(a*n+b) with a=11, b=15 : 2^n - 24 : 1 solutions, e.g. n=10
(a*n+b) with a=11, b=15 : 2^n - 25 : 1 solutions, e.g. n=104
(a*n+b) with a=11, b=15 : 2^n - 28 : 1 solutions, e.g. n=157
(a*n+b) with a=11, b=15 : 2^n - 32 : 7 solutions, e.g. n=365
(a*n+b) with a=11, b=15 : 2^n - 35 : 1 solutions, e.g. n=272
(a*n+b) with a=11, b=15 : 2^n - 36 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=15 : 2^n - 38 : 1 solutions, e.g. n=189
(a*n+b) with a=11, b=15 : 2^n - 40 : 1 solutions, e.g. n=107
(a*n+b) with a=11, b=16 : 2^n - -40 : 1 solutions, e.g. n=115
(a*n+b) with a=11, b=16 : 2^n - -39 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=16 : 2^n - -38 : 1 solutions, e.g. n=369
(a*n+b) with a=11, b=16 : 2^n - -34 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=16 : 2^n - -32 : 1 solutions, e.g. n=70
(a*n+b) with a=11, b=16 : 2^n - -30 : 1 solutions, e.g. n=90
(a*n+b) with a=11, b=16 : 2^n - -29 : 1 solutions, e.g. n=131
(a*n+b) with a=11, b=16 : 2^n - -18 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=16 : 2^n - -16 : 1 solutions, e.g. n=92
(a*n+b) with a=11, b=16 : 2^n - -11 : 1 solutions, e.g. n=261
(a*n+b) with a=11, b=16 : 2^n - -8 : 1 solutions, e.g. n=50
(a*n+b) with a=11, b=16 : 2^n - -7 : 1 solutions, e.g. n=11
(a*n+b) with a=11, b=16 : 2^n - -6 : 1 solutions, e.g. n=18
(a*n+b) with a=11, b=16 : 2^n - -2 : 1 solutions, e.g. n=22
(a*n+b) with a=11, b=16 : 2^n - 1 : 1 solutions, e.g. n=45
(a*n+b) with a=11, b=16 : 2^n - 2 : 4 solutions, e.g. n=326
(a*n+b) with a=11, b=16 : 2^n - 4 : 3 solutions, e.g. n=354
(a*n+b) with a=11, b=16 : 2^n - 5 : 1 solutions, e.g. n=41
(a*n+b) with a=11, b=16 : 2^n - 7 : 1 solutions, e.g. n=15
(a*n+b) with a=11, b=16 : 2^n - 8 : 5 solutions, e.g. n=228
(a*n+b) with a=11, b=16 : 2^n - 16 : 6 solutions, e.g. n=388
(a*n+b) with a=11, b=16 : 2^n - 19 : 1 solutions, e.g. n=51
(a*n+b) with a=11, b=16 : 2^n - 24 : 2 solutions, e.g. n=72
(a*n+b) with a=11, b=16 : 2^n - 27 : 1 solutions, e.g. n=33
(a*n+b) with a=11, b=16 : 2^n - 28 : 1 solutions, e.g. n=20
(a*n+b) with a=11, b=16 : 2^n - 30 : 1 solutions, e.g. n=86
(a*n+b) with a=11, b=16 : 2^n - 31 : 1 solutions, e.g. n=221
(a*n+b) with a=11, b=16 : 2^n - 32 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=16 : 2^n - 35 : 2 solutions, e.g. n=35
(a*n+b) with a=11, b=16 : 2^n - 36 : 2 solutions, e.g. n=236
(a*n+b) with a=11, b=16 : 2^n - 38 : 1 solutions, e.g. n=19
(a*n+b) with a=11, b=17 : 2^n - -40 : 1 solutions, e.g. n=5
(a*n+b) with a=11, b=17 : 2^n - -38 : 1 solutions, e.g. n=150
(a*n+b) with a=11, b=17 : 2^n - -35 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=17 : 2^n - -32 : 2 solutions, e.g. n=19
(a*n+b) with a=11, b=17 : 2^n - -22 : 2 solutions, e.g. n=23
(a*n+b) with a=11, b=17 : 2^n - -20 : 1 solutions, e.g. n=195
(a*n+b) with a=11, b=17 : 2^n - -19 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=17 : 2^n - -8 : 1 solutions, e.g. n=73
(a*n+b) with a=11, b=17 : 2^n - -4 : 2 solutions, e.g. n=40
(a*n+b) with a=11, b=17 : 2^n - -2 : 1 solutions, e.g. n=27
(a*n+b) with a=11, b=17 : 2^n - 4 : 3 solutions, e.g. n=122
(a*n+b) with a=11, b=17 : 2^n - 8 : 5 solutions, e.g. n=83
(a*n+b) with a=11, b=17 : 2^n - 10 : 1 solutions, e.g. n=91
(a*n+b) with a=11, b=17 : 2^n - 12 : 1 solutions, e.g. n=33
(a*n+b) with a=11, b=17 : 2^n - 16 : 2 solutions, e.g. n=62
(a*n+b) with a=11, b=17 : 2^n - 32 : 12 solutions, e.g. n=345
(a*n+b) with a=11, b=17 : 2^n - 34 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=17 : 2^n - 36 : 1 solutions, e.g. n=372
(a*n+b) with a=11, b=18 : 2^n - -40 : 2 solutions, e.g. n=64
(a*n+b) with a=11, b=18 : 2^n - -37 : 1 solutions, e.g. n=11
(a*n+b) with a=11, b=18 : 2^n - -36 : 3 solutions, e.g. n=70
(a*n+b) with a=11, b=18 : 2^n - -26 : 1 solutions, e.g. n=248
(a*n+b) with a=11, b=18 : 2^n - -20 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=18 : 2^n - -19 : 1 solutions, e.g. n=13
(a*n+b) with a=11, b=18 : 2^n - -16 : 1 solutions, e.g. n=22
(a*n+b) with a=11, b=18 : 2^n - -10 : 1 solutions, e.g. n=68
(a*n+b) with a=11, b=18 : 2^n - -4 : 2 solutions, e.g. n=86
(a*n+b) with a=11, b=18 : 2^n - -1 : 1 solutions, e.g. n=45
(a*n+b) with a=11, b=18 : 2^n - 2 : 2 solutions, e.g. n=217
(a*n+b) with a=11, b=18 : 2^n - 3 : 1 solutions, e.g. n=121
(a*n+b) with a=11, b=18 : 2^n - 4 : 6 solutions, e.g. n=254
(a*n+b) with a=11, b=18 : 2^n - 8 : 4 solutions, e.g. n=147
(a*n+b) with a=11, b=18 : 2^n - 11 : 1 solutions, e.g. n=15
(a*n+b) with a=11, b=18 : 2^n - 16 : 5 solutions, e.g. n=292
(a*n+b) with a=11, b=18 : 2^n - 22 : 1 solutions, e.g. n=103
(a*n+b) with a=11, b=18 : 2^n - 26 : 1 solutions, e.g. n=332
(a*n+b) with a=11, b=18 : 2^n - 28 : 1 solutions, e.g. n=396
(a*n+b) with a=11, b=18 : 2^n - 32 : 6 solutions, e.g. n=365
(a*n+b) with a=11, b=18 : 2^n - 33 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=18 : 2^n - 40 : 1 solutions, e.g. n=348
(a*n+b) with a=11, b=19 : 2^n - -38 : 1 solutions, e.g. n=69
(a*n+b) with a=11, b=19 : 2^n - -37 : 2 solutions, e.g. n=92
(a*n+b) with a=11, b=19 : 2^n - -33 : 1 solutions, e.g. n=290
(a*n+b) with a=11, b=19 : 2^n - -32 : 2 solutions, e.g. n=327
(a*n+b) with a=11, b=19 : 2^n - -29 : 1 solutions, e.g. n=316
(a*n+b) with a=11, b=19 : 2^n - -28 : 1 solutions, e.g. n=61
(a*n+b) with a=11, b=19 : 2^n - -27 : 1 solutions, e.g. n=354
(a*n+b) with a=11, b=19 : 2^n - -21 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=19 : 2^n - -16 : 1 solutions, e.g. n=247
(a*n+b) with a=11, b=19 : 2^n - -8 : 3 solutions, e.g. n=258
(a*n+b) with a=11, b=19 : 2^n - 1 : 3 solutions, e.g. n=276
(a*n+b) with a=11, b=19 : 2^n - 2 : 3 solutions, e.g. n=361
(a*n+b) with a=11, b=19 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=19 : 2^n - 8 : 5 solutions, e.g. n=243
(a*n+b) with a=11, b=19 : 2^n - 11 : 1 solutions, e.g. n=96
(a*n+b) with a=11, b=19 : 2^n - 16 : 6 solutions, e.g. n=172
(a*n+b) with a=11, b=19 : 2^n - 19 : 2 solutions, e.g. n=26
(a*n+b) with a=11, b=19 : 2^n - 22 : 2 solutions, e.g. n=197
(a*n+b) with a=11, b=19 : 2^n - 32 : 8 solutions, e.g. n=397
(a*n+b) with a=11, b=19 : 2^n - 34 : 1 solutions, e.g. n=22
(a*n+b) with a=11, b=19 : 2^n - 40 : 1 solutions, e.g. n=9
(a*n+b) with a=11, b=20 : 2^n - -40 : 1 solutions, e.g. n=58
(a*n+b) with a=11, b=20 : 2^n - -38 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=20 : 2^n - -36 : 1 solutions, e.g. n=90
(a*n+b) with a=11, b=20 : 2^n - -32 : 1 solutions, e.g. n=74
(a*n+b) with a=11, b=20 : 2^n - -22 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=20 : 2^n - -16 : 2 solutions, e.g. n=274
(a*n+b) with a=11, b=20 : 2^n - -12 : 1 solutions, e.g. n=367
(a*n+b) with a=11, b=20 : 2^n - -8 : 2 solutions, e.g. n=54
(a*n+b) with a=11, b=20 : 2^n - -2 : 1 solutions, e.g. n=127
(a*n+b) with a=11, b=20 : 2^n - 2 : 3 solutions, e.g. n=378
(a*n+b) with a=11, b=20 : 2^n - 4 : 4 solutions, e.g. n=38
(a*n+b) with a=11, b=20 : 2^n - 8 : 3 solutions, e.g. n=115
(a*n+b) with a=11, b=20 : 2^n - 9 : 1 solutions, e.g. n=247
(a*n+b) with a=11, b=20 : 2^n - 16 : 6 solutions, e.g. n=372
(a*n+b) with a=11, b=20 : 2^n - 20 : 1 solutions, e.g. n=304
(a*n+b) with a=11, b=20 : 2^n - 22 : 1 solutions, e.g. n=46
(a*n+b) with a=11, b=20 : 2^n - 23 : 1 solutions, e.g. n=15
(a*n+b) with a=11, b=20 : 2^n - 28 : 1 solutions, e.g. n=14
(a*n+b) with a=11, b=20 : 2^n - 31 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=20 : 2^n - 32 : 5 solutions, e.g. n=257
(a*n+b) with a=11, b=20 : 2^n - 36 : 2 solutions, e.g. n=40
(a*n+b) with a=11, b=20 : 2^n - 40 : 1 solutions, e.g. n=8
(a*n+b) with a=11, b=21 : 2^n - -40 : 2 solutions, e.g. n=285
(a*n+b) with a=11, b=21 : 2^n - -39 : 1 solutions, e.g. n=2
(a*n+b) with a=11, b=21 : 2^n - -35 : 1 solutions, e.g. n=12
(a*n+b) with a=11, b=21 : 2^n - -34 : 1 solutions, e.g. n=64
(a*n+b) with a=11, b=21 : 2^n - -32 : 1 solutions, e.g. n=95
(a*n+b) with a=11, b=21 : 2^n - -24 : 1 solutions, e.g. n=10
(a*n+b) with a=11, b=21 : 2^n - -23 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=21 : 2^n - -20 : 1 solutions, e.g. n=22
(a*n+b) with a=11, b=21 : 2^n - -15 : 1 solutions, e.g. n=20
(a*n+b) with a=11, b=21 : 2^n - -8 : 2 solutions, e.g. n=138
(a*n+b) with a=11, b=21 : 2^n - -4 : 2 solutions, e.g. n=296
(a*n+b) with a=11, b=21 : 2^n - 1 : 2 solutions, e.g. n=252
(a*n+b) with a=11, b=21 : 2^n - 2 : 1 solutions, e.g. n=91
(a*n+b) with a=11, b=21 : 2^n - 4 : 3 solutions, e.g. n=134
(a*n+b) with a=11, b=21 : 2^n - 8 : 7 solutions, e.g. n=237
(a*n+b) with a=11, b=21 : 2^n - 9 : 1 solutions, e.g. n=106
(a*n+b) with a=11, b=21 : 2^n - 10 : 1 solutions, e.g. n=312
(a*n+b) with a=11, b=21 : 2^n - 16 : 2 solutions, e.g. n=148
(a*n+b) with a=11, b=21 : 2^n - 22 : 1 solutions, e.g. n=126
(a*n+b) with a=11, b=21 : 2^n - 30 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=21 : 2^n - 32 : 8 solutions, e.g. n=329
(a*n+b) with a=11, b=21 : 2^n - 38 : 1 solutions, e.g. n=8
(a*n+b) with a=11, b=22 : 2^n - -40 : 2 solutions, e.g. n=102
(a*n+b) with a=11, b=22 : 2^n - -37 : 1 solutions, e.g. n=37
(a*n+b) with a=11, b=22 : 2^n - -34 : 1 solutions, e.g. n=25
(a*n+b) with a=11, b=22 : 2^n - -32 : 2 solutions, e.g. n=30
(a*n+b) with a=11, b=22 : 2^n - -31 : 2 solutions, e.g. n=361
(a*n+b) with a=11, b=22 : 2^n - -24 : 2 solutions, e.g. n=26
(a*n+b) with a=11, b=22 : 2^n - -23 : 1 solutions, e.g. n=45
(a*n+b) with a=11, b=22 : 2^n - -10 : 1 solutions, e.g. n=20
(a*n+b) with a=11, b=22 : 2^n - -2 : 1 solutions, e.g. n=16
(a*n+b) with a=11, b=22 : 2^n - 2 : 7 solutions, e.g. n=391
(a*n+b) with a=11, b=22 : 2^n - 4 : 7 solutions, e.g. n=362
(a*n+b) with a=11, b=22 : 2^n - 8 : 10 solutions, e.g. n=363
(a*n+b) with a=11, b=22 : 2^n - 16 : 8 solutions, e.g. n=364
(a*n+b) with a=11, b=22 : 2^n - 20 : 1 solutions, e.g. n=36
(a*n+b) with a=11, b=22 : 2^n - 28 : 1 solutions, e.g. n=9
(a*n+b) with a=11, b=22 : 2^n - 29 : 2 solutions, e.g. n=17
(a*n+b) with a=11, b=22 : 2^n - 32 : 2 solutions, e.g. n=215
(a*n+b) with a=11, b=22 : 2^n - 35 : 1 solutions, e.g. n=21
(a*n+b) with a=11, b=22 : 2^n - 36 : 1 solutions, e.g. n=8
(a*n+b) with a=11, b=22 : 2^n - 40 : 1 solutions, e.g. n=77
(a*n+b) with a=11, b=23 : 2^n - -40 : 1 solutions, e.g. n=10
(a*n+b) with a=11, b=23 : 2^n - -38 : 1 solutions, e.g. n=206
(a*n+b) with a=11, b=23 : 2^n - -37 : 1 solutions, e.g. n=274
(a*n+b) with a=11, b=23 : 2^n - -32 : 2 solutions, e.g. n=60
(a*n+b) with a=11, b=23 : 2^n - -25 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=23 : 2^n - -8 : 1 solutions, e.g. n=393
(a*n+b) with a=11, b=23 : 2^n - -6 : 1 solutions, e.g. n=45
(a*n+b) with a=11, b=23 : 2^n - -4 : 1 solutions, e.g. n=29
(a*n+b) with a=11, b=23 : 2^n - -1 : 1 solutions, e.g. n=378
(a*n+b) with a=11, b=23 : 2^n - 1 : 1 solutions, e.g. n=252
(a*n+b) with a=11, b=23 : 2^n - 2 : 1 solutions, e.g. n=217
(a*n+b) with a=11, b=23 : 2^n - 4 : 4 solutions, e.g. n=338
(a*n+b) with a=11, b=23 : 2^n - 8 : 5 solutions, e.g. n=381
(a*n+b) with a=11, b=23 : 2^n - 16 : 6 solutions, e.g. n=212
(a*n+b) with a=11, b=23 : 2^n - 24 : 1 solutions, e.g. n=9
(a*n+b) with a=11, b=23 : 2^n - 25 : 2 solutions, e.g. n=374
(a*n+b) with a=11, b=23 : 2^n - 28 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=23 : 2^n - 31 : 1 solutions, e.g. n=20
(a*n+b) with a=11, b=23 : 2^n - 32 : 9 solutions, e.g. n=245
(a*n+b) with a=11, b=23 : 2^n - 34 : 1 solutions, e.g. n=8
(a*n+b) with a=11, b=23 : 2^n - 38 : 1 solutions, e.g. n=18
(a*n+b) with a=11, b=23 : 2^n - 40 : 1 solutions, e.g. n=385
(a*n+b) with a=11, b=24 : 2^n - -38 : 1 solutions, e.g. n=18
(a*n+b) with a=11, b=24 : 2^n - -36 : 1 solutions, e.g. n=307
(a*n+b) with a=11, b=24 : 2^n - -29 : 1 solutions, e.g. n=83
(a*n+b) with a=11, b=24 : 2^n - -28 : 1 solutions, e.g. n=81
(a*n+b) with a=11, b=24 : 2^n - -26 : 1 solutions, e.g. n=6
(a*n+b) with a=11, b=24 : 2^n - -16 : 3 solutions, e.g. n=214
(a*n+b) with a=11, b=24 : 2^n - -2 : 3 solutions, e.g. n=122
(a*n+b) with a=11, b=24 : 2^n - 2 : 1 solutions, e.g. n=181
(a*n+b) with a=11, b=24 : 2^n - 4 : 2 solutions, e.g. n=44
(a*n+b) with a=11, b=24 : 2^n - 8 : 5 solutions, e.g. n=195
(a*n+b) with a=11, b=24 : 2^n - 9 : 1 solutions, e.g. n=13
(a*n+b) with a=11, b=24 : 2^n - 16 : 4 solutions, e.g. n=64
(a*n+b) with a=11, b=24 : 2^n - 17 : 1 solutions, e.g. n=159
(a*n+b) with a=11, b=24 : 2^n - 18 : 2 solutions, e.g. n=113
(a*n+b) with a=11, b=24 : 2^n - 20 : 1 solutions, e.g. n=9
(a*n+b) with a=11, b=24 : 2^n - 27 : 1 solutions, e.g. n=7
(a*n+b) with a=11, b=24 : 2^n - 28 : 1 solutions, e.g. n=98
(a*n+b) with a=11, b=24 : 2^n - 29 : 1 solutions, e.g. n=59
(a*n+b) with a=11, b=24 : 2^n - 30 : 1 solutions, e.g. n=38
(a*n+b) with a=11, b=24 : 2^n - 32 : 5 solutions, e.g. n=260
(a*n+b) with a=11, b=24 : 2^n - 36 : 1 solutions, e.g. n=67
(a*n+b) with a=11, b=24 : 2^n - 38 : 1 solutions, e.g. n=19
(a*n+b) with a=11, b=24 : 2^n - 40 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=0 : 2^n - -40 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=0 : 2^n - -32 : 2 solutions, e.g. n=8
(a*n+b) with a=12, b=0 : 2^n - -28 : 4 solutions, e.g. n=45
(a*n+b) with a=12, b=0 : 2^n - -20 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=0 : 2^n - -8 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=0 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=0 : 2^n - 8 : 33 solutions, e.g. n=399
(a*n+b) with a=12, b=0 : 2^n - 16 : 27 solutions, e.g. n=388
(a*n+b) with a=12, b=0 : 2^n - 28 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=0 : 2^n - 32 : 11 solutions, e.g. n=365
(a*n+b) with a=12, b=1 : 2^n - -35 : 2 solutions, e.g. n=76
(a*n+b) with a=12, b=1 : 2^n - -33 : 2 solutions, e.g. n=9
(a*n+b) with a=12, b=1 : 2^n - -32 : 3 solutions, e.g. n=230
(a*n+b) with a=12, b=1 : 2^n - -29 : 2 solutions, e.g. n=5
(a*n+b) with a=12, b=1 : 2^n - -21 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=1 : 2^n - -19 : 1 solutions, e.g. n=318
(a*n+b) with a=12, b=1 : 2^n - -15 : 3 solutions, e.g. n=323
(a*n+b) with a=12, b=1 : 2^n - -9 : 2 solutions, e.g. n=14
(a*n+b) with a=12, b=1 : 2^n - -1 : 9 solutions, e.g. n=394
(a*n+b) with a=12, b=1 : 2^n - 1 : 16 solutions, e.g. n=390
(a*n+b) with a=12, b=1 : 2^n - 4 : 2 solutions, e.g. n=142
(a*n+b) with a=12, b=1 : 2^n - 7 : 1 solutions, e.g. n=15
(a*n+b) with a=12, b=1 : 2^n - 8 : 2 solutions, e.g. n=18
(a*n+b) with a=12, b=1 : 2^n - 9 : 1 solutions, e.g. n=282
(a*n+b) with a=12, b=1 : 2^n - 16 : 2 solutions, e.g. n=40
(a*n+b) with a=12, b=1 : 2^n - 24 : 1 solutions, e.g. n=29
(a*n+b) with a=12, b=1 : 2^n - 28 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=1 : 2^n - 29 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=1 : 2^n - 30 : 2 solutions, e.g. n=214
(a*n+b) with a=12, b=1 : 2^n - 32 : 1 solutions, e.g. n=5
(a*n+b) with a=12, b=1 : 2^n - 35 : 1 solutions, e.g. n=21
(a*n+b) with a=12, b=1 : 2^n - 36 : 2 solutions, e.g. n=332
(a*n+b) with a=12, b=2 : 2^n - -40 : 1 solutions, e.g. n=42
(a*n+b) with a=12, b=2 : 2^n - -38 : 4 solutions, e.g. n=247
(a*n+b) with a=12, b=2 : 2^n - -36 : 1 solutions, e.g. n=16
(a*n+b) with a=12, b=2 : 2^n - -34 : 1 solutions, e.g. n=4
(a*n+b) with a=12, b=2 : 2^n - -30 : 2 solutions, e.g. n=5
(a*n+b) with a=12, b=2 : 2^n - -28 : 1 solutions, e.g. n=49
(a*n+b) with a=12, b=2 : 2^n - -24 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=2 : 2^n - -22 : 3 solutions, e.g. n=88
(a*n+b) with a=12, b=2 : 2^n - -20 : 1 solutions, e.g. n=70
(a*n+b) with a=12, b=2 : 2^n - -16 : 2 solutions, e.g. n=40
(a*n+b) with a=12, b=2 : 2^n - -14 : 1 solutions, e.g. n=35
(a*n+b) with a=12, b=2 : 2^n - -10 : 2 solutions, e.g. n=20
(a*n+b) with a=12, b=2 : 2^n - -4 : 1 solutions, e.g. n=236
(a*n+b) with a=12, b=2 : 2^n - 2 : 2 solutions, e.g. n=169
(a*n+b) with a=12, b=2 : 2^n - 4 : 2 solutions, e.g. n=134
(a*n+b) with a=12, b=2 : 2^n - 8 : 4 solutions, e.g. n=99
(a*n+b) with a=12, b=2 : 2^n - 14 : 1 solutions, e.g. n=114
(a*n+b) with a=12, b=2 : 2^n - 16 : 5 solutions, e.g. n=284
(a*n+b) with a=12, b=2 : 2^n - 18 : 1 solutions, e.g. n=39
(a*n+b) with a=12, b=2 : 2^n - 26 : 1 solutions, e.g. n=244
(a*n+b) with a=12, b=2 : 2^n - 28 : 2 solutions, e.g. n=126
(a*n+b) with a=12, b=2 : 2^n - 30 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=2 : 2^n - 32 : 3 solutions, e.g. n=160
(a*n+b) with a=12, b=2 : 2^n - 34 : 1 solutions, e.g. n=187
(a*n+b) with a=12, b=2 : 2^n - 38 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=3 : 2^n - -40 : 1 solutions, e.g. n=35
(a*n+b) with a=12, b=3 : 2^n - -35 : 1 solutions, e.g. n=4
(a*n+b) with a=12, b=3 : 2^n - -32 : 1 solutions, e.g. n=14
(a*n+b) with a=12, b=3 : 2^n - -31 : 3 solutions, e.g. n=47
(a*n+b) with a=12, b=3 : 2^n - -28 : 1 solutions, e.g. n=39
(a*n+b) with a=12, b=3 : 2^n - -26 : 1 solutions, e.g. n=292
(a*n+b) with a=12, b=3 : 2^n - -23 : 2 solutions, e.g. n=44
(a*n+b) with a=12, b=3 : 2^n - -20 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=3 : 2^n - -19 : 1 solutions, e.g. n=45
(a*n+b) with a=12, b=3 : 2^n - -17 : 1 solutions, e.g. n=294
(a*n+b) with a=12, b=3 : 2^n - -13 : 1 solutions, e.g. n=125
(a*n+b) with a=12, b=3 : 2^n - -11 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=3 : 2^n - 1 : 26 solutions, e.g. n=388
(a*n+b) with a=12, b=3 : 2^n - 2 : 2 solutions, e.g. n=321
(a*n+b) with a=12, b=3 : 2^n - 4 : 7 solutions, e.g. n=302
(a*n+b) with a=12, b=3 : 2^n - 8 : 1 solutions, e.g. n=3
(a*n+b) with a=12, b=3 : 2^n - 11 : 1 solutions, e.g. n=15
(a*n+b) with a=12, b=3 : 2^n - 16 : 2 solutions, e.g. n=16
(a*n+b) with a=12, b=3 : 2^n - 23 : 5 solutions, e.g. n=313
(a*n+b) with a=12, b=3 : 2^n - 26 : 1 solutions, e.g. n=169
(a*n+b) with a=12, b=3 : 2^n - 29 : 1 solutions, e.g. n=105
(a*n+b) with a=12, b=3 : 2^n - 31 : 2 solutions, e.g. n=20
(a*n+b) with a=12, b=3 : 2^n - 32 : 6 solutions, e.g. n=383
(a*n+b) with a=12, b=3 : 2^n - 40 : 1 solutions, e.g. n=10
(a*n+b) with a=12, b=4 : 2^n - -36 : 1 solutions, e.g. n=4
(a*n+b) with a=12, b=4 : 2^n - -32 : 5 solutions, e.g. n=110
(a*n+b) with a=12, b=4 : 2^n - -24 : 3 solutions, e.g. n=288
(a*n+b) with a=12, b=4 : 2^n - -16 : 1 solutions, e.g. n=139
(a*n+b) with a=12, b=4 : 2^n - -12 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=4 : 2^n - -8 : 1 solutions, e.g. n=171
(a*n+b) with a=12, b=4 : 2^n - 4 : 4 solutions, e.g. n=338
(a*n+b) with a=12, b=4 : 2^n - 8 : 9 solutions, e.g. n=363
(a*n+b) with a=12, b=4 : 2^n - 16 : 6 solutions, e.g. n=289
(a*n+b) with a=12, b=4 : 2^n - 32 : 10 solutions, e.g. n=329
(a*n+b) with a=12, b=4 : 2^n - 36 : 2 solutions, e.g. n=88
(a*n+b) with a=12, b=4 : 2^n - 40 : 2 solutions, e.g. n=182
(a*n+b) with a=12, b=5 : 2^n - -37 : 1 solutions, e.g. n=4
(a*n+b) with a=12, b=5 : 2^n - -36 : 2 solutions, e.g. n=193
(a*n+b) with a=12, b=5 : 2^n - -33 : 3 solutions, e.g. n=45
(a*n+b) with a=12, b=5 : 2^n - -25 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=5 : 2^n - -24 : 1 solutions, e.g. n=20
(a*n+b) with a=12, b=5 : 2^n - -23 : 1 solutions, e.g. n=364
(a*n+b) with a=12, b=5 : 2^n - -21 : 1 solutions, e.g. n=57
(a*n+b) with a=12, b=5 : 2^n - -20 : 1 solutions, e.g. n=153
(a*n+b) with a=12, b=5 : 2^n - -19 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=5 : 2^n - -16 : 2 solutions, e.g. n=134
(a*n+b) with a=12, b=5 : 2^n - -15 : 1 solutions, e.g. n=74
(a*n+b) with a=12, b=5 : 2^n - -13 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=5 : 2^n - -7 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=5 : 2^n - -4 : 1 solutions, e.g. n=200
(a*n+b) with a=12, b=5 : 2^n - -1 : 2 solutions, e.g. n=330
(a*n+b) with a=12, b=5 : 2^n - 4 : 2 solutions, e.g. n=398
(a*n+b) with a=12, b=5 : 2^n - 6 : 1 solutions, e.g. n=124
(a*n+b) with a=12, b=5 : 2^n - 8 : 2 solutions, e.g. n=303
(a*n+b) with a=12, b=5 : 2^n - 13 : 1 solutions, e.g. n=32
(a*n+b) with a=12, b=5 : 2^n - 15 : 1 solutions, e.g. n=69
(a*n+b) with a=12, b=5 : 2^n - 16 : 3 solutions, e.g. n=100
(a*n+b) with a=12, b=5 : 2^n - 23 : 1 solutions, e.g. n=15
(a*n+b) with a=12, b=5 : 2^n - 24 : 1 solutions, e.g. n=10
(a*n+b) with a=12, b=5 : 2^n - 29 : 2 solutions, e.g. n=237
(a*n+b) with a=12, b=5 : 2^n - 32 : 4 solutions, e.g. n=341
(a*n+b) with a=12, b=5 : 2^n - 33 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=5 : 2^n - 34 : 1 solutions, e.g. n=50
(a*n+b) with a=12, b=5 : 2^n - 36 : 2 solutions, e.g. n=40
(a*n+b) with a=12, b=5 : 2^n - 37 : 1 solutions, e.g. n=31
(a*n+b) with a=12, b=5 : 2^n - 38 : 2 solutions, e.g. n=19
(a*n+b) with a=12, b=5 : 2^n - 39 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=6 : 2^n - -38 : 3 solutions, e.g. n=80
(a*n+b) with a=12, b=6 : 2^n - -34 : 3 solutions, e.g. n=45
(a*n+b) with a=12, b=6 : 2^n - -32 : 1 solutions, e.g. n=60
(a*n+b) with a=12, b=6 : 2^n - -26 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=6 : 2^n - -22 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=6 : 2^n - -16 : 6 solutions, e.g. n=373
(a*n+b) with a=12, b=6 : 2^n - -14 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=6 : 2^n - -2 : 14 solutions, e.g. n=376
(a*n+b) with a=12, b=6 : 2^n - 2 : 13 solutions, e.g. n=385
(a*n+b) with a=12, b=6 : 2^n - 4 : 8 solutions, e.g. n=342
(a*n+b) with a=12, b=6 : 2^n - 8 : 3 solutions, e.g. n=339
(a*n+b) with a=12, b=6 : 2^n - 16 : 8 solutions, e.g. n=328
(a*n+b) with a=12, b=6 : 2^n - 28 : 1 solutions, e.g. n=14
(a*n+b) with a=12, b=6 : 2^n - 32 : 4 solutions, e.g. n=225
(a*n+b) with a=12, b=6 : 2^n - 34 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=6 : 2^n - 38 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=7 : 2^n - -39 : 1 solutions, e.g. n=4
(a*n+b) with a=12, b=7 : 2^n - -37 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=7 : 2^n - -35 : 2 solutions, e.g. n=5
(a*n+b) with a=12, b=7 : 2^n - -33 : 1 solutions, e.g. n=181
(a*n+b) with a=12, b=7 : 2^n - -30 : 1 solutions, e.g. n=381
(a*n+b) with a=12, b=7 : 2^n - -29 : 1 solutions, e.g. n=45
(a*n+b) with a=12, b=7 : 2^n - -27 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=7 : 2^n - -24 : 3 solutions, e.g. n=246
(a*n+b) with a=12, b=7 : 2^n - -15 : 2 solutions, e.g. n=173
(a*n+b) with a=12, b=7 : 2^n - -14 : 1 solutions, e.g. n=286
(a*n+b) with a=12, b=7 : 2^n - -13 : 1 solutions, e.g. n=200
(a*n+b) with a=12, b=7 : 2^n - 1 : 1 solutions, e.g. n=84
(a*n+b) with a=12, b=7 : 2^n - 2 : 1 solutions, e.g. n=49
(a*n+b) with a=12, b=7 : 2^n - 3 : 1 solutions, e.g. n=19
(a*n+b) with a=12, b=7 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=7 : 2^n - 5 : 1 solutions, e.g. n=212
(a*n+b) with a=12, b=7 : 2^n - 8 : 2 solutions, e.g. n=10
(a*n+b) with a=12, b=7 : 2^n - 15 : 2 solutions, e.g. n=241
(a*n+b) with a=12, b=7 : 2^n - 16 : 3 solutions, e.g. n=104
(a*n+b) with a=12, b=7 : 2^n - 18 : 1 solutions, e.g. n=165
(a*n+b) with a=12, b=7 : 2^n - 19 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=7 : 2^n - 23 : 1 solutions, e.g. n=70
(a*n+b) with a=12, b=7 : 2^n - 27 : 1 solutions, e.g. n=121
(a*n+b) with a=12, b=7 : 2^n - 29 : 1 solutions, e.g. n=21
(a*n+b) with a=12, b=7 : 2^n - 32 : 2 solutions, e.g. n=170
(a*n+b) with a=12, b=7 : 2^n - 34 : 1 solutions, e.g. n=73
(a*n+b) with a=12, b=7 : 2^n - 35 : 2 solutions, e.g. n=32
(a*n+b) with a=12, b=7 : 2^n - 37 : 2 solutions, e.g. n=22
(a*n+b) with a=12, b=8 : 2^n - -40 : 2 solutions, e.g. n=67
(a*n+b) with a=12, b=8 : 2^n - -36 : 2 solutions, e.g. n=5
(a*n+b) with a=12, b=8 : 2^n - -32 : 1 solutions, e.g. n=50
(a*n+b) with a=12, b=8 : 2^n - -28 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=8 : 2^n - -24 : 2 solutions, e.g. n=52
(a*n+b) with a=12, b=8 : 2^n - -16 : 3 solutions, e.g. n=160
(a*n+b) with a=12, b=8 : 2^n - -12 : 1 solutions, e.g. n=25
(a*n+b) with a=12, b=8 : 2^n - -8 : 3 solutions, e.g. n=21
(a*n+b) with a=12, b=8 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=8 : 2^n - 8 : 3 solutions, e.g. n=113
(a*n+b) with a=12, b=8 : 2^n - 16 : 3 solutions, e.g. n=124
(a*n+b) with a=12, b=8 : 2^n - 28 : 1 solutions, e.g. n=351
(a*n+b) with a=12, b=8 : 2^n - 32 : 5 solutions, e.g. n=221
(a*n+b) with a=12, b=8 : 2^n - 36 : 2 solutions, e.g. n=7
(a*n+b) with a=12, b=9 : 2^n - -38 : 1 solutions, e.g. n=26
(a*n+b) with a=12, b=9 : 2^n - -37 : 2 solutions, e.g. n=5
(a*n+b) with a=12, b=9 : 2^n - -35 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=9 : 2^n - -32 : 1 solutions, e.g. n=170
(a*n+b) with a=12, b=9 : 2^n - -29 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=9 : 2^n - -26 : 1 solutions, e.g. n=138
(a*n+b) with a=12, b=9 : 2^n - -17 : 2 solutions, e.g. n=24
(a*n+b) with a=12, b=9 : 2^n - -14 : 1 solutions, e.g. n=32
(a*n+b) with a=12, b=9 : 2^n - -10 : 2 solutions, e.g. n=75
(a*n+b) with a=12, b=9 : 2^n - -8 : 1 solutions, e.g. n=10
(a*n+b) with a=12, b=9 : 2^n - 1 : 10 solutions, e.g. n=360
(a*n+b) with a=12, b=9 : 2^n - 2 : 2 solutions, e.g. n=253
(a*n+b) with a=12, b=9 : 2^n - 4 : 2 solutions, e.g. n=386
(a*n+b) with a=12, b=9 : 2^n - 8 : 4 solutions, e.g. n=311
(a*n+b) with a=12, b=9 : 2^n - 10 : 1 solutions, e.g. n=16
(a*n+b) with a=12, b=9 : 2^n - 16 : 3 solutions, e.g. n=346
(a*n+b) with a=12, b=9 : 2^n - 17 : 2 solutions, e.g. n=33
(a*n+b) with a=12, b=9 : 2^n - 19 : 1 solutions, e.g. n=18
(a*n+b) with a=12, b=9 : 2^n - 25 : 2 solutions, e.g. n=194
(a*n+b) with a=12, b=9 : 2^n - 28 : 1 solutions, e.g. n=130
(a*n+b) with a=12, b=9 : 2^n - 32 : 4 solutions, e.g. n=365
(a*n+b) with a=12, b=9 : 2^n - 35 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=9 : 2^n - 37 : 3 solutions, e.g. n=112
(a*n+b) with a=12, b=10 : 2^n - -38 : 3 solutions, e.g. n=68
(a*n+b) with a=12, b=10 : 2^n - -30 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=10 : 2^n - -26 : 2 solutions, e.g. n=30
(a*n+b) with a=12, b=10 : 2^n - -22 : 1 solutions, e.g. n=31
(a*n+b) with a=12, b=10 : 2^n - -18 : 2 solutions, e.g. n=94
(a*n+b) with a=12, b=10 : 2^n - -16 : 2 solutions, e.g. n=18
(a*n+b) with a=12, b=10 : 2^n - -10 : 1 solutions, e.g. n=194
(a*n+b) with a=12, b=10 : 2^n - -4 : 1 solutions, e.g. n=42
(a*n+b) with a=12, b=10 : 2^n - 4 : 2 solutions, e.g. n=110
(a*n+b) with a=12, b=10 : 2^n - 6 : 2 solutions, e.g. n=143
(a*n+b) with a=12, b=10 : 2^n - 8 : 4 solutions, e.g. n=113
(a*n+b) with a=12, b=10 : 2^n - 14 : 1 solutions, e.g. n=50
(a*n+b) with a=12, b=10 : 2^n - 16 : 2 solutions, e.g. n=103
(a*n+b) with a=12, b=10 : 2^n - 28 : 1 solutions, e.g. n=52
(a*n+b) with a=12, b=10 : 2^n - 32 : 4 solutions, e.g. n=125
(a*n+b) with a=12, b=10 : 2^n - 34 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=10 : 2^n - 36 : 2 solutions, e.g. n=248
(a*n+b) with a=12, b=10 : 2^n - 38 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=10 : 2^n - 40 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=11 : 2^n - -39 : 2 solutions, e.g. n=5
(a*n+b) with a=12, b=11 : 2^n - -33 : 2 solutions, e.g. n=31
(a*n+b) with a=12, b=11 : 2^n - -31 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=11 : 2^n - -29 : 1 solutions, e.g. n=32
(a*n+b) with a=12, b=11 : 2^n - -24 : 1 solutions, e.g. n=10
(a*n+b) with a=12, b=11 : 2^n - -22 : 1 solutions, e.g. n=27
(a*n+b) with a=12, b=11 : 2^n - -20 : 1 solutions, e.g. n=61
(a*n+b) with a=12, b=11 : 2^n - -19 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=11 : 2^n - -10 : 1 solutions, e.g. n=21
(a*n+b) with a=12, b=11 : 2^n - -7 : 1 solutions, e.g. n=159
(a*n+b) with a=12, b=11 : 2^n - -2 : 1 solutions, e.g. n=56
(a*n+b) with a=12, b=11 : 2^n - 2 : 1 solutions, e.g. n=37
(a*n+b) with a=12, b=11 : 2^n - 4 : 3 solutions, e.g. n=62
(a*n+b) with a=12, b=11 : 2^n - 8 : 2 solutions, e.g. n=43
(a*n+b) with a=12, b=11 : 2^n - 9 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=11 : 2^n - 11 : 1 solutions, e.g. n=112
(a*n+b) with a=12, b=11 : 2^n - 16 : 4 solutions, e.g. n=292
(a*n+b) with a=12, b=11 : 2^n - 18 : 1 solutions, e.g. n=87
(a*n+b) with a=12, b=11 : 2^n - 19 : 1 solutions, e.g. n=46
(a*n+b) with a=12, b=11 : 2^n - 20 : 2 solutions, e.g. n=54
(a*n+b) with a=12, b=11 : 2^n - 21 : 1 solutions, e.g. n=55
(a*n+b) with a=12, b=11 : 2^n - 27 : 2 solutions, e.g. n=357
(a*n+b) with a=12, b=11 : 2^n - 31 : 1 solutions, e.g. n=393
(a*n+b) with a=12, b=11 : 2^n - 32 : 3 solutions, e.g. n=149
(a*n+b) with a=12, b=11 : 2^n - 33 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=11 : 2^n - 34 : 1 solutions, e.g. n=42
(a*n+b) with a=12, b=11 : 2^n - 36 : 2 solutions, e.g. n=88
(a*n+b) with a=12, b=11 : 2^n - 39 : 3 solutions, e.g. n=183
(a*n+b) with a=12, b=11 : 2^n - 40 : 1 solutions, e.g. n=336
(a*n+b) with a=12, b=12 : 2^n - -40 : 6 solutions, e.g. n=97
(a*n+b) with a=12, b=12 : 2^n - -32 : 2 solutions, e.g. n=10
(a*n+b) with a=12, b=12 : 2^n - -20 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=12 : 2^n - 4 : 33 solutions, e.g. n=398
(a*n+b) with a=12, b=12 : 2^n - 8 : 2 solutions, e.g. n=153
(a*n+b) with a=12, b=12 : 2^n - 16 : 11 solutions, e.g. n=364
(a*n+b) with a=12, b=12 : 2^n - 32 : 25 solutions, e.g. n=389
(a*n+b) with a=12, b=12 : 2^n - 40 : 5 solutions, e.g. n=168
(a*n+b) with a=12, b=13 : 2^n - -40 : 2 solutions, e.g. n=180
(a*n+b) with a=12, b=13 : 2^n - -39 : 1 solutions, e.g. n=62
(a*n+b) with a=12, b=13 : 2^n - -33 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=13 : 2^n - -31 : 1 solutions, e.g. n=206
(a*n+b) with a=12, b=13 : 2^n - -30 : 1 solutions, e.g. n=22
(a*n+b) with a=12, b=13 : 2^n - -28 : 1 solutions, e.g. n=204
(a*n+b) with a=12, b=13 : 2^n - -22 : 1 solutions, e.g. n=131
(a*n+b) with a=12, b=13 : 2^n - -21 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=13 : 2^n - -16 : 3 solutions, e.g. n=229
(a*n+b) with a=12, b=13 : 2^n - 2 : 1 solutions, e.g. n=141
(a*n+b) with a=12, b=13 : 2^n - 4 : 2 solutions, e.g. n=17
(a*n+b) with a=12, b=13 : 2^n - 8 : 2 solutions, e.g. n=39
(a*n+b) with a=12, b=13 : 2^n - 12 : 1 solutions, e.g. n=28
(a*n+b) with a=12, b=13 : 2^n - 14 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=13 : 2^n - 15 : 2 solutions, e.g. n=213
(a*n+b) with a=12, b=13 : 2^n - 16 : 1 solutions, e.g. n=4
(a*n+b) with a=12, b=13 : 2^n - 18 : 2 solutions, e.g. n=331
(a*n+b) with a=12, b=13 : 2^n - 27 : 3 solutions, e.g. n=242
(a*n+b) with a=12, b=13 : 2^n - 28 : 2 solutions, e.g. n=169
(a*n+b) with a=12, b=13 : 2^n - 29 : 1 solutions, e.g. n=318
(a*n+b) with a=12, b=13 : 2^n - 31 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=13 : 2^n - 32 : 2 solutions, e.g. n=65
(a*n+b) with a=12, b=13 : 2^n - 36 : 1 solutions, e.g. n=57
(a*n+b) with a=12, b=13 : 2^n - 37 : 1 solutions, e.g. n=157
(a*n+b) with a=12, b=13 : 2^n - 38 : 1 solutions, e.g. n=8
(a*n+b) with a=12, b=14 : 2^n - -40 : 1 solutions, e.g. n=317
(a*n+b) with a=12, b=14 : 2^n - -34 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=14 : 2^n - -30 : 1 solutions, e.g. n=86
(a*n+b) with a=12, b=14 : 2^n - -22 : 2 solutions, e.g. n=104
(a*n+b) with a=12, b=14 : 2^n - -20 : 1 solutions, e.g. n=41
(a*n+b) with a=12, b=14 : 2^n - -18 : 1 solutions, e.g. n=15
(a*n+b) with a=12, b=14 : 2^n - -14 : 1 solutions, e.g. n=48
(a*n+b) with a=12, b=14 : 2^n - -12 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=14 : 2^n - -10 : 1 solutions, e.g. n=69
(a*n+b) with a=12, b=14 : 2^n - -8 : 2 solutions, e.g. n=39
(a*n+b) with a=12, b=14 : 2^n - -2 : 1 solutions, e.g. n=235
(a*n+b) with a=12, b=14 : 2^n - 2 : 1 solutions, e.g. n=133
(a*n+b) with a=12, b=14 : 2^n - 4 : 4 solutions, e.g. n=98
(a*n+b) with a=12, b=14 : 2^n - 8 : 5 solutions, e.g. n=283
(a*n+b) with a=12, b=14 : 2^n - 14 : 2 solutions, e.g. n=125
(a*n+b) with a=12, b=14 : 2^n - 16 : 3 solutions, e.g. n=159
(a*n+b) with a=12, b=14 : 2^n - 24 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=14 : 2^n - 28 : 1 solutions, e.g. n=16
(a*n+b) with a=12, b=14 : 2^n - 30 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=14 : 2^n - 32 : 4 solutions, e.g. n=213
(a*n+b) with a=12, b=14 : 2^n - 36 : 1 solutions, e.g. n=8
(a*n+b) with a=12, b=15 : 2^n - -38 : 2 solutions, e.g. n=26
(a*n+b) with a=12, b=15 : 2^n - -35 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=15 : 2^n - -25 : 2 solutions, e.g. n=103
(a*n+b) with a=12, b=15 : 2^n - -23 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=15 : 2^n - -20 : 1 solutions, e.g. n=34
(a*n+b) with a=12, b=15 : 2^n - -16 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=15 : 2^n - -14 : 1 solutions, e.g. n=38
(a*n+b) with a=12, b=15 : 2^n - -13 : 1 solutions, e.g. n=291
(a*n+b) with a=12, b=15 : 2^n - -10 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=15 : 2^n - 1 : 2 solutions, e.g. n=320
(a*n+b) with a=12, b=15 : 2^n - 2 : 6 solutions, e.g. n=301
(a*n+b) with a=12, b=15 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=15 : 2^n - 8 : 2 solutions, e.g. n=15
(a*n+b) with a=12, b=15 : 2^n - 13 : 1 solutions, e.g. n=168
(a*n+b) with a=12, b=15 : 2^n - 16 : 6 solutions, e.g. n=382
(a*n+b) with a=12, b=15 : 2^n - 20 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=15 : 2^n - 25 : 2 solutions, e.g. n=82
(a*n+b) with a=12, b=15 : 2^n - 29 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=15 : 2^n - 32 : 1 solutions, e.g. n=5
(a*n+b) with a=12, b=15 : 2^n - 34 : 1 solutions, e.g. n=8
(a*n+b) with a=12, b=15 : 2^n - 38 : 1 solutions, e.g. n=79
(a*n+b) with a=12, b=15 : 2^n - 40 : 1 solutions, e.g. n=42
(a*n+b) with a=12, b=16 : 2^n - -40 : 1 solutions, e.g. n=38
(a*n+b) with a=12, b=16 : 2^n - -36 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=16 : 2^n - -32 : 2 solutions, e.g. n=187
(a*n+b) with a=12, b=16 : 2^n - -28 : 1 solutions, e.g. n=25
(a*n+b) with a=12, b=16 : 2^n - -24 : 3 solutions, e.g. n=134
(a*n+b) with a=12, b=16 : 2^n - -16 : 3 solutions, e.g. n=109
(a*n+b) with a=12, b=16 : 2^n - -12 : 2 solutions, e.g. n=287
(a*n+b) with a=12, b=16 : 2^n - -8 : 1 solutions, e.g. n=138
(a*n+b) with a=12, b=16 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=16 : 2^n - 8 : 5 solutions, e.g. n=267
(a*n+b) with a=12, b=16 : 2^n - 16 : 5 solutions, e.g. n=328
(a*n+b) with a=12, b=16 : 2^n - 20 : 1 solutions, e.g. n=181
(a*n+b) with a=12, b=16 : 2^n - 24 : 2 solutions, e.g. n=391
(a*n+b) with a=12, b=16 : 2^n - 28 : 2 solutions, e.g. n=289
(a*n+b) with a=12, b=16 : 2^n - 32 : 9 solutions, e.g. n=236
(a*n+b) with a=12, b=16 : 2^n - 36 : 2 solutions, e.g. n=249
(a*n+b) with a=12, b=17 : 2^n - -38 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=17 : 2^n - -37 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=17 : 2^n - -25 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=17 : 2^n - -22 : 1 solutions, e.g. n=42
(a*n+b) with a=12, b=17 : 2^n - -18 : 2 solutions, e.g. n=192
(a*n+b) with a=12, b=17 : 2^n - -12 : 1 solutions, e.g. n=19
(a*n+b) with a=12, b=17 : 2^n - -10 : 1 solutions, e.g. n=152
(a*n+b) with a=12, b=17 : 2^n - -8 : 2 solutions, e.g. n=133
(a*n+b) with a=12, b=17 : 2^n - -2 : 1 solutions, e.g. n=199
(a*n+b) with a=12, b=17 : 2^n - 2 : 1 solutions, e.g. n=397
(a*n+b) with a=12, b=17 : 2^n - 3 : 1 solutions, e.g. n=123
(a*n+b) with a=12, b=17 : 2^n - 4 : 2 solutions, e.g. n=302
(a*n+b) with a=12, b=17 : 2^n - 8 : 3 solutions, e.g. n=99
(a*n+b) with a=12, b=17 : 2^n - 12 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=17 : 2^n - 16 : 4 solutions, e.g. n=340
(a*n+b) with a=12, b=17 : 2^n - 17 : 1 solutions, e.g. n=49
(a*n+b) with a=12, b=17 : 2^n - 18 : 2 solutions, e.g. n=39
(a*n+b) with a=12, b=17 : 2^n - 19 : 2 solutions, e.g. n=18
(a*n+b) with a=12, b=17 : 2^n - 27 : 2 solutions, e.g. n=63
(a*n+b) with a=12, b=17 : 2^n - 28 : 1 solutions, e.g. n=21
(a*n+b) with a=12, b=17 : 2^n - 30 : 1 solutions, e.g. n=8
(a*n+b) with a=12, b=17 : 2^n - 32 : 2 solutions, e.g. n=120
(a*n+b) with a=12, b=17 : 2^n - 34 : 1 solutions, e.g. n=360
(a*n+b) with a=12, b=17 : 2^n - 37 : 1 solutions, e.g. n=355
(a*n+b) with a=12, b=18 : 2^n - -38 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=18 : 2^n - -34 : 1 solutions, e.g. n=263
(a*n+b) with a=12, b=18 : 2^n - -26 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=18 : 2^n - -16 : 1 solutions, e.g. n=59
(a*n+b) with a=12, b=18 : 2^n - -8 : 6 solutions, e.g. n=372
(a*n+b) with a=12, b=18 : 2^n - 2 : 7 solutions, e.g. n=341
(a*n+b) with a=12, b=18 : 2^n - 4 : 3 solutions, e.g. n=338
(a*n+b) with a=12, b=18 : 2^n - 8 : 9 solutions, e.g. n=399
(a*n+b) with a=12, b=18 : 2^n - 14 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=18 : 2^n - 16 : 4 solutions, e.g. n=224
(a*n+b) with a=12, b=18 : 2^n - 26 : 2 solutions, e.g. n=25
(a*n+b) with a=12, b=18 : 2^n - 28 : 2 solutions, e.g. n=42
(a*n+b) with a=12, b=18 : 2^n - 32 : 1 solutions, e.g. n=5
(a*n+b) with a=12, b=18 : 2^n - 40 : 1 solutions, e.g. n=38
(a*n+b) with a=12, b=19 : 2^n - -39 : 2 solutions, e.g. n=22
(a*n+b) with a=12, b=19 : 2^n - -38 : 1 solutions, e.g. n=62
(a*n+b) with a=12, b=19 : 2^n - -33 : 1 solutions, e.g. n=13
(a*n+b) with a=12, b=19 : 2^n - -32 : 1 solutions, e.g. n=226
(a*n+b) with a=12, b=19 : 2^n - -27 : 3 solutions, e.g. n=81
(a*n+b) with a=12, b=19 : 2^n - -24 : 2 solutions, e.g. n=339
(a*n+b) with a=12, b=19 : 2^n - -21 : 1 solutions, e.g. n=64
(a*n+b) with a=12, b=19 : 2^n - -15 : 1 solutions, e.g. n=380
(a*n+b) with a=12, b=19 : 2^n - -12 : 3 solutions, e.g. n=245
(a*n+b) with a=12, b=19 : 2^n - -7 : 1 solutions, e.g. n=285
(a*n+b) with a=12, b=19 : 2^n - 1 : 1 solutions, e.g. n=48
(a*n+b) with a=12, b=19 : 2^n - 4 : 2 solutions, e.g. n=9
(a*n+b) with a=12, b=19 : 2^n - 8 : 3 solutions, e.g. n=103
(a*n+b) with a=12, b=19 : 2^n - 9 : 1 solutions, e.g. n=164
(a*n+b) with a=12, b=19 : 2^n - 16 : 2 solutions, e.g. n=169
(a*n+b) with a=12, b=19 : 2^n - 17 : 1 solutions, e.g. n=72
(a*n+b) with a=12, b=19 : 2^n - 21 : 1 solutions, e.g. n=12
(a*n+b) with a=12, b=19 : 2^n - 25 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=19 : 2^n - 26 : 1 solutions, e.g. n=8
(a*n+b) with a=12, b=19 : 2^n - 30 : 1 solutions, e.g. n=160
(a*n+b) with a=12, b=19 : 2^n - 32 : 2 solutions, e.g. n=41
(a*n+b) with a=12, b=19 : 2^n - 35 : 1 solutions, e.g. n=32
(a*n+b) with a=12, b=19 : 2^n - 37 : 1 solutions, e.g. n=101
(a*n+b) with a=12, b=19 : 2^n - 40 : 1 solutions, e.g. n=295
(a*n+b) with a=12, b=20 : 2^n - -40 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=20 : 2^n - -32 : 4 solutions, e.g. n=215
(a*n+b) with a=12, b=20 : 2^n - -28 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=20 : 2^n - -24 : 1 solutions, e.g. n=39
(a*n+b) with a=12, b=20 : 2^n - -20 : 1 solutions, e.g. n=66
(a*n+b) with a=12, b=20 : 2^n - -8 : 1 solutions, e.g. n=159
(a*n+b) with a=12, b=20 : 2^n - -4 : 2 solutions, e.g. n=20
(a*n+b) with a=12, b=20 : 2^n - 4 : 2 solutions, e.g. n=112
(a*n+b) with a=12, b=20 : 2^n - 8 : 2 solutions, e.g. n=123
(a*n+b) with a=12, b=20 : 2^n - 16 : 4 solutions, e.g. n=220
(a*n+b) with a=12, b=20 : 2^n - 24 : 4 solutions, e.g. n=390
(a*n+b) with a=12, b=20 : 2^n - 28 : 2 solutions, e.g. n=16
(a*n+b) with a=12, b=20 : 2^n - 32 : 10 solutions, e.g. n=365
(a*n+b) with a=12, b=20 : 2^n - 36 : 2 solutions, e.g. n=286
(a*n+b) with a=12, b=21 : 2^n - -37 : 1 solutions, e.g. n=27
(a*n+b) with a=12, b=21 : 2^n - -35 : 1 solutions, e.g. n=58
(a*n+b) with a=12, b=21 : 2^n - -34 : 1 solutions, e.g. n=21
(a*n+b) with a=12, b=21 : 2^n - -31 : 1 solutions, e.g. n=35
(a*n+b) with a=12, b=21 : 2^n - -29 : 3 solutions, e.g. n=292
(a*n+b) with a=12, b=21 : 2^n - -22 : 1 solutions, e.g. n=321
(a*n+b) with a=12, b=21 : 2^n - -19 : 1 solutions, e.g. n=25
(a*n+b) with a=12, b=21 : 2^n - -16 : 1 solutions, e.g. n=169
(a*n+b) with a=12, b=21 : 2^n - -13 : 1 solutions, e.g. n=137
(a*n+b) with a=12, b=21 : 2^n - -7 : 1 solutions, e.g. n=31
(a*n+b) with a=12, b=21 : 2^n - -5 : 2 solutions, e.g. n=74
(a*n+b) with a=12, b=21 : 2^n - -4 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=21 : 2^n - 1 : 2 solutions, e.g. n=252
(a*n+b) with a=12, b=21 : 2^n - 2 : 1 solutions, e.g. n=385
(a*n+b) with a=12, b=21 : 2^n - 4 : 4 solutions, e.g. n=310
(a*n+b) with a=12, b=21 : 2^n - 5 : 1 solutions, e.g. n=15
(a*n+b) with a=12, b=21 : 2^n - 8 : 3 solutions, e.g. n=345
(a*n+b) with a=12, b=21 : 2^n - 14 : 1 solutions, e.g. n=129
(a*n+b) with a=12, b=21 : 2^n - 16 : 4 solutions, e.g. n=364
(a*n+b) with a=12, b=21 : 2^n - 22 : 3 solutions, e.g. n=110
(a*n+b) with a=12, b=21 : 2^n - 23 : 2 solutions, e.g. n=91
(a*n+b) with a=12, b=21 : 2^n - 32 : 4 solutions, e.g. n=77
(a*n+b) with a=12, b=21 : 2^n - 37 : 1 solutions, e.g. n=10
(a*n+b) with a=12, b=21 : 2^n - 40 : 2 solutions, e.g. n=216
(a*n+b) with a=12, b=22 : 2^n - -34 : 3 solutions, e.g. n=344
(a*n+b) with a=12, b=22 : 2^n - -30 : 2 solutions, e.g. n=97
(a*n+b) with a=12, b=22 : 2^n - -8 : 2 solutions, e.g. n=17
(a*n+b) with a=12, b=22 : 2^n - -2 : 1 solutions, e.g. n=41
(a*n+b) with a=12, b=22 : 2^n - 2 : 1 solutions, e.g. n=109
(a*n+b) with a=12, b=22 : 2^n - 4 : 4 solutions, e.g. n=112
(a*n+b) with a=12, b=22 : 2^n - 8 : 3 solutions, e.g. n=399
(a*n+b) with a=12, b=22 : 2^n - 14 : 1 solutions, e.g. n=51
(a*n+b) with a=12, b=22 : 2^n - 16 : 4 solutions, e.g. n=124
(a*n+b) with a=12, b=22 : 2^n - 18 : 2 solutions, e.g. n=247
(a*n+b) with a=12, b=22 : 2^n - 20 : 1 solutions, e.g. n=8
(a*n+b) with a=12, b=22 : 2^n - 22 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=22 : 2^n - 28 : 2 solutions, e.g. n=161
(a*n+b) with a=12, b=22 : 2^n - 30 : 1 solutions, e.g. n=10
(a*n+b) with a=12, b=22 : 2^n - 32 : 3 solutions, e.g. n=275
(a*n+b) with a=12, b=22 : 2^n - 38 : 1 solutions, e.g. n=19
(a*n+b) with a=12, b=22 : 2^n - 40 : 1 solutions, e.g. n=138
(a*n+b) with a=12, b=23 : 2^n - -39 : 4 solutions, e.g. n=238
(a*n+b) with a=12, b=23 : 2^n - -31 : 1 solutions, e.g. n=6
(a*n+b) with a=12, b=23 : 2^n - -27 : 1 solutions, e.g. n=57
(a*n+b) with a=12, b=23 : 2^n - -23 : 1 solutions, e.g. n=221
(a*n+b) with a=12, b=23 : 2^n - -22 : 1 solutions, e.g. n=165
(a*n+b) with a=12, b=23 : 2^n - -12 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=23 : 2^n - -11 : 1 solutions, e.g. n=26
(a*n+b) with a=12, b=23 : 2^n - -10 : 1 solutions, e.g. n=60
(a*n+b) with a=12, b=23 : 2^n - -5 : 1 solutions, e.g. n=20
(a*n+b) with a=12, b=23 : 2^n - -1 : 1 solutions, e.g. n=55
(a*n+b) with a=12, b=23 : 2^n - 1 : 1 solutions, e.g. n=36
(a*n+b) with a=12, b=23 : 2^n - 2 : 2 solutions, e.g. n=61
(a*n+b) with a=12, b=23 : 2^n - 4 : 2 solutions, e.g. n=42
(a*n+b) with a=12, b=23 : 2^n - 8 : 4 solutions, e.g. n=291
(a*n+b) with a=12, b=23 : 2^n - 9 : 1 solutions, e.g. n=86
(a*n+b) with a=12, b=23 : 2^n - 10 : 2 solutions, e.g. n=53
(a*n+b) with a=12, b=23 : 2^n - 16 : 3 solutions, e.g. n=148
(a*n+b) with a=12, b=23 : 2^n - 17 : 1 solutions, e.g. n=41
(a*n+b) with a=12, b=23 : 2^n - 18 : 2 solutions, e.g. n=87
(a*n+b) with a=12, b=23 : 2^n - 20 : 1 solutions, e.g. n=335
(a*n+b) with a=12, b=23 : 2^n - 21 : 1 solutions, e.g. n=7
(a*n+b) with a=12, b=23 : 2^n - 23 : 2 solutions, e.g. n=160
(a*n+b) with a=12, b=23 : 2^n - 27 : 1 solutions, e.g. n=28
(a*n+b) with a=12, b=23 : 2^n - 30 : 1 solutions, e.g. n=64
(a*n+b) with a=12, b=23 : 2^n - 31 : 1 solutions, e.g. n=56
(a*n+b) with a=12, b=23 : 2^n - 32 : 3 solutions, e.g. n=365
(a*n+b) with a=12, b=23 : 2^n - 33 : 1 solutions, e.g. n=11
(a*n+b) with a=12, b=24 : 2^n - -32 : 2 solutions, e.g. n=20
(a*n+b) with a=12, b=24 : 2^n - -28 : 1 solutions, e.g. n=17
(a*n+b) with a=12, b=24 : 2^n - -16 : 1 solutions, e.g. n=9
(a*n+b) with a=12, b=24 : 2^n - 4 : 1 solutions, e.g. n=2
(a*n+b) with a=12, b=24 : 2^n - 8 : 11 solutions, e.g. n=363
(a*n+b) with a=12, b=24 : 2^n - 16 : 22 solutions, e.g. n=388
(a*n+b) with a=12, b=24 : 2^n - 20 : 4 solutions, e.g. n=167
(a*n+b) with a=12, b=24 : 2^n - 32 : 7 solutions, e.g. n=299
(a*n+b) with a=12, b=24 : 2^n - 40 : 1 solutions, e.g. n=24

[showing lines 9966-10801 of 10801; full output saved to C:\Users\davea\.local\share\opencode\shell\42e98eab183787e1641ac0843d92011618d78c46\sh_24b422533001RejrCWKjeKRLLD.out]
> build · flint-40b-free
The coupled sweep was too noisy, and sympy isn't installed. Let me rewrite both scripts properly.
[0m← [0mWrite /tmp/opencode/agent4_coupled2.py
Created file successfully: C:/tmp/opencode/agent4_coupled2.py
[0m← [0mWrite /tmp/opencode/agent4_sweep.py
Wrote file successfully: C:/tmp/opencode/agent4_sweep.py
> build · flint-40b-free
[0m$ [0mpython /tmp/opencode/agent4_sweep.py
=== FAMILY 1: k = 1 - 2^i (i>=2, excluding known -1) ===
k=-3: n -> [5, 917, 3223]
k=-7: n -> [3, 15, 75]
k=-15: n -> [17, 3679]
k=-31: n -> [3, 11, 39, 371]
k=-63: n -> [5, 13]
k=-127: n -> [3, 9, 15, 43, 255, 639, 3655]
k=-255: n -> [257, 2681]
k=-511: n -> [3, 19, 519]
k=-1023: n -> [5, 41]
k=-2047: n -> [3, 15, 35, 55, 203, 411, 455, 683, 2639]
k=-4095: n -> [17, 241]
k=-8191: n -> [3, 9, 2731, 2733]
k=-16383: n -> [5, 29, 77, 113, 3277]
k=-32767: n -> [3, 11, 15, 57, 69, 255, 331, 533, 2321, 3855, 4335]

=== FAMILY 2: k = 2^i + 1 (i>=2) ===
k=5: n -> [3]
k=9: n -> [7]
k=17: n -> [3, 5, 9, 45, 99]
k=33: n -> [31]
k=65: n -> [3, 7, 57]
k=129: n -> [127, 4997]
k=257: n -> [3, 5, 17, 25, 249, 425]
k=513: n -> [7, 73, 3377]
k=1025: n -> [3, 9, 11, 27, 31, 171, 339, 341, 513, 667, 1881]
k=2049: n -> [23, 89, 2047]
k=4097: n -> [3, 5, 7, 13, 49, 87, 141, 285, 343, 637, 4047]
k=8193: n -> []

=== FAMILY 3: k = 2^a - 2^b and k = 2^a + 2^b ===
k=6: n -> [2]
k=10: n -> [2, 6, 18]
k=14: n -> [2, 3, 10, 1010]
k=18: n -> [2, 14, 35, 77, 98, 686, 1715]
k=30: n -> [2, 7, 26, 49, 238]
k=34: n -> [2, 6, 10, 30, 110, 330, 1410]
k=62: n -> [2, 3, 5, 9, 45, 58, 345, 598]...
k=66: n -> [2, 62]
k=4: n -> [2, 4, 6, 10, 12, 14, 22, 26]...
k=12: n -> [2, 4, 5]
k=28: n -> [2, 4, 6, 12, 13, 18, 36, 54]...
k=36: n -> [2, 4, 17, 20, 697, 1738, 2060]
k=60: n -> [2, 4, 14, 29, 44, 119, 841]
k=68: n -> [2, 3, 4, 11, 15, 52, 75, 375]...
k=124: n -> [2, 4, 6, 10, 12, 30, 50, 61]...
k=132: n -> [2, 4, 5, 13, 25, 116, 325, 1325]...
k=8: n -> [2, 3, 4, 8, 9, 15, 21, 33]...
k=24: n -> [2, 4, 8, 10, 11, 50, 232]
k=56: n -> [2, 3, 4, 8, 20, 26, 40, 220]...
k=72: n -> [2, 4, 5, 7, 8, 28, 34, 184]...
k=120: n -> [2, 4, 8, 52, 58, 59, 136, 1768]...
k=136: n -> [2, 4, 6, 8, 12, 18, 20, 22]...
k=248: n -> [2, 3, 4, 8, 15, 41, 116, 122]
k=264: n -> [2, 4, 8, 10, 26, 124, 131, 190]
k=16: n -> [2, 4, 6, 7, 8, 12, 16, 20]...
k=48: n -> [2, 4, 8, 16, 22, 23, 104, 572]
k=112: n -> [2, 4, 5, 6, 8, 11, 12, 16]...
k=144: n -> [2, 4, 8, 10, 14, 16, 56, 71]...
k=240: n -> [2, 4, 7, 8, 16, 17, 28, 112]...
k=272: n -> [2, 3, 4, 5, 8, 16, 33, 134]
k=496: n -> [2, 4, 6, 8, 12, 13, 16, 18]...
k=528: n -> [2, 4, 8, 16, 136, 155, 262, 263]...

=== FAMILY 4: k = c*2^i, odd |c| >= 3 ===
k=5: n -> [3]
k=6: n -> [2]
k=7: n -> [5, 25, 1727]
k=9: n -> [7]
k=10: n -> [2, 6, 18]
k=11: n -> [3]
k=12: n -> [2, 4, 5]
k=13: n -> [11, 95]
k=14: n -> [2, 3, 10, 1010]
k=15: n -> [13, 481]
k=17: n -> [3, 5, 9, 45, 99]
k=18: n -> [2, 14, 35, 77, 98, 686, 1715]
k=20: n -> [2, 3, 4, 2951]
k=21: n -> [19]
k=22: n -> [2, 5, 6, 42]
k=24: n -> [2, 4, 8, 10, 11, 50, 232]
k=25: n -> [23]
k=26: n -> [2, 3, 9, 22, 27, 2714]
k=27: n -> [5]
k=28: n -> [2, 4, 6, 12, 13, 18, 36, 54]...
k=30: n -> [2, 7, 26, 49, 238]
k=33: n -> [31]
k=34: n -> [2, 6, 10, 30, 110, 330, 1410]
k=35: n -> [3, 9, 11, 477, 671]
k=36: n -> [2, 4, 17, 20, 697, 1738, 2060]
k=39: n -> [37, 623]
k=40: n -> [2, 4, 6, 8, 12, 19, 24, 156]...
k=42: n -> [2, 5, 38]
k=44: n -> [2, 3, 4, 7, 9, 10, 28, 70]...
k=45: n -> [43]
k=50: n -> [2, 3, 21, 46, 147, 1311]
k=51: n -> [7]
k=52: n -> [2, 4, 5, 6, 12]
k=54: n -> [2, 10, 13, 970]
k=56: n -> [2, 3, 4, 8, 20, 26, 40, 220]...
k=60: n -> [2, 4, 14, 29, 44, 119, 841]
k=66: n -> [2, 62]
k=68: n -> [2, 3, 4, 11, 15, 52, 75, 375]...
k=70: n -> [2, 6, 17, 22]
k=72: n -> [2, 4, 5, 7, 8, 28, 34, 184]...
k=78: n -> [2, 19, 74, 115]
k=84: n -> [2, 4, 10, 41, 68, 470]
k=88: n -> [2, 4, 6, 8, 12, 14, 24, 35]...
k=90: n -> [2, 11, 86]
k=100: n -> [2, 4, 6, 7, 12, 18, 28, 36]...
k=102: n -> [2, 5, 14]
k=104: n -> [2, 3, 4, 8, 10, 17, 44, 152]...
k=108: n -> [2, 4, 26, 53, 92, 95]
k=120: n -> [2, 4, 8, 52, 58, 59, 136, 1768]...
k=132: n -> [2, 4, 5, 13, 25, 116, 325, 1325]...
k=136: n -> [2, 4, 6, 8, 12, 18, 20, 22]...
k=140: n -> [2, 3, 4, 23, 33, 34, 124, 442]...
k=156: n -> [2, 4, 7, 11, 20, 28, 38, 380]...
k=168: n -> [2, 4, 8, 76, 82, 83, 88, 418]
k=180: n -> [2, 4, 22, 89, 164]
k=200: n -> [2, 3, 4, 8, 11, 14, 56, 92]...
k=204: n -> [2, 4, 10, 101, 188, 410, 817]
k=216: n -> [2, 4, 8, 20, 40, 106, 107]
k=264: n -> [2, 4, 8, 10, 26, 124, 131, 190]
k=280: n -> [2, 4, 6, 8, 12, 18, 24, 36]...
k=312: n -> [2, 4, 5, 8, 14, 22, 31, 56]...
k=360: n -> [2, 4, 8, 104, 172, 178, 179, 1352]
k=408: n -> [2, 4, 7, 8, 28, 29, 152, 202]...

=== details of found solutions (n>1) ===
n=3=2^0*3 omega_o=1
n=5=2^0*5 omega_o=1
n=917=2^0*7*131 omega_o=2
n=7=2^0*7 omega_o=1
n=3=2^0*3 omega_o=1
n=5=2^0*5 omega_o=1
n=9=2^0*3 omega_o=1
n=45=2^0*3*5 omega_o=2
n=99=2^0*3*11 omega_o=2
n=31=2^0*31 omega_o=1
n=5=2^0*5 omega_o=1
n=25=2^0*5 omega_o=1
n=1727=2^0*11*157 omega_o=2
n=3=2^0*3 omega_o=1
n=11=2^0*11 omega_o=1
n=95=2^0*5*19 omega_o=2
n=13=2^0*13 omega_o=1
n=481=2^0*13*37 omega_o=2
n=19=2^0*19 omega_o=1
n=23=2^0*23 omega_o=1
n=5=2^0*5 omega_o=1
n=3=2^0*3 omega_o=1
n=9=2^0*3 omega_o=1
n=11=2^0*11 omega_o=1
n=477=2^0*3*53 omega_o=2
n=671=2^0*11*61 omega_o=2
n=3=2^0*3 omega_o=1
n=15=2^0*3*5 omega_o=2
n=75=2^0*3*5 omega_o=2
n=11=2^0*11 omega_o=1
n=121=2^0*11 omega_o=1
n=323=2^0*17*19 omega_o=2
n=13=2^0*13 omega_o=1
n=2=2^1*1 omega_o=0
n=2=2^1*1 omega_o=0
n=6=2^1*3 omega_o=1
n=18=2^1*3 omega_o=1
n=2=2^1*1 omega_o=0
n=3=2^0*3 omega_o=1
n=10=2^1*5 omega_o=1
n=1010=2^1*5*101 omega_o=2
n=2=2^1*1 omega_o=0
n=7=2^0*7 omega_o=1
n=26=2^1*13 omega_o=1
n=49=2^0*7 omega_o=1
n=238=2^1*7*17 omega_o=2
n=2=2^1*1 omega_o=0
n=4=2^2*1 omega_o=0
n=5=2^0*5 omega_o=1
n=2=2^1*1 omega_o=0
n=3=2^0*3 omega_o=1
n=4=2^2*1 omega_o=0
n=2951=2^0*13*227 omega_o=2
n=2=2^1*1 omega_o=0
n=4=2^2*1 omega_o=0
n=6=2^1*3 omega_o=1
n=12=2^2*3 omega_o=1
n=13=2^0*13 omega_o=1
n=18=2^1*3 omega_o=1
n=36=2^2*3 omega_o=1
n=54=2^1*3 omega_o=1
n=108=2^2*3 omega_o=1
n=1356=2^2*3*113 omega_o=2
n=2041=2^0*13*157 omega_o=2
n=2=2^1*1 omega_o=0
n=4=2^2*1 omega_o=0
n=17=2^0*17 omega_o=1
n=20=2^2*5 omega_o=1
n=697=2^0*17*41 omega_o=2
n=1738=2^1*11*79 omega_o=2
n=2060=2^2*5*103 omega_o=2
n=2=2^1*1 omega_o=0
n=5=2^0*5 omega_o=1
n=38=2^1*19 omega_o=1
n=2=2^1*1 omega_o=0
n=3=2^0*3 omega_o=1
n=4=2^2*1 omega_o=0
n=7=2^0*7 omega_o=1
n=9=2^0*3 omega_o=1
n=10=2^1*5 omega_o=1
n=28=2^2*7 omega_o=1
n=70=2^1*5*7 omega_o=2
n=117=2^0*3*13 omega_o=2
n=1204=2^2*7*43 omega_o=2
[0m$ [0mpython /tmp/opencode/agent4_coupled2.py
(a*n+b) | 2^n - -38  with a=7, b=8 : n solutions = [[22, 58]]
(a*n+b) | 2^n - -20  with a=7, b=8 : n solutions = [[4, 29, 70]]
(a*n+b) | 2^n - -16  with a=7, b=8 : n solutions = [[38, 39]]
(a*n+b) | 2^n - 4  with a=7, b=8 : n solutions = [[2, 52]]
(a*n+b) | 2^n - 8  with a=7, b=8 : n solutions = [[3, 11, 17]]
(a*n+b) | 2^n - 14  with a=7, b=8 : n solutions = [[6, 7]]
(a*n+b) | 2^n - 16  with a=7, b=8 : n solutions = [[4, 16, 24, 28, 32, 76]]
(a*n+b) | 2^n - 32  with a=7, b=8 : n solutions = [[5, 44, 47, 61]]
(a*n+b) | 2^n - 48  with a=7, b=8 : n solutions = [[2, 12]]
(a*n+b) | 2^n - 52  with a=7, b=8 : n solutions = [[4, 27]]
(a*n+b) | 2^n - -46  with a=7, b=9 : n solutions = [[7, 16]]
(a*n+b) | 2^n - -42  with a=7, b=9 : n solutions = [[2, 23]]
(a*n+b) | 2^n - -28  with a=7, b=9 : n solutions = [[45, 53]]
(a*n+b) | 2^n - -22  with a=7, b=9 : n solutions = [[3, 75]]
(a*n+b) | 2^n - -16  with a=7, b=9 : n solutions = [[11, 37]]
(a*n+b) | 2^n - -12  with a=7, b=9 : n solutions = [[5, 22, 70]]
(a*n+b) | 2^n - -8  with a=7, b=9 : n solutions = [[13, 29]]
(a*n+b) | 2^n - -3  with a=7, b=9 : n solutions = [[10, 52]]
(a*n+b) | 2^n - 1  with a=7, b=9 : n solutions = [[60, 72]]
(a*n+b) | 2^n - 4  with a=7, b=9 : n solutions = [[2, 12]]
(a*n+b) | 2^n - 8  with a=7, b=9 : n solutions = [[3, 9, 25, 31, 32, 43, 63]]
(a*n+b) | 2^n - 13  with a=7, b=9 : n solutions = [[6, 14]]
(a*n+b) | 2^n - 16  with a=7, b=9 : n solutions = [[4, 48]]
(a*n+b) | 2^n - 32  with a=7, b=9 : n solutions = [[5, 33, 41]]
(a*n+b) | 2^n - 43  with a=7, b=9 : n solutions = [[42, 76]]
(a*n+b) | 2^n - 50  with a=7, b=9 : n solutions = [[2, 15]]
(a*n+b) | 2^n - -54  with a=7, b=10 : n solutions = [[3, 21, 28]]
(a*n+b) | 2^n - -40  with a=7, b=10 : n solutions = [[6, 11, 12]]
(a*n+b) | 2^n - -32  with a=7, b=10 : n solutions = [[14, 46, 49]]
(a*n+b) | 2^n - 4  with a=7, b=10 : n solutions = [[2, 22, 24]]
(a*n+b) | 2^n - 8  with a=7, b=10 : n solutions = [[3, 17, 35, 63]]
(a*n+b) | 2^n - 16  with a=7, b=10 : n solutions = [[4, 34, 60, 74]]
(a*n+b) | 2^n - 22  with a=7, b=10 : n solutions = [[16, 32]]
(a*n+b) | 2^n - 32  with a=7, b=10 : n solutions = [[5, 23, 65]]
(a*n+b) | 2^n - 44  with a=7, b=10 : n solutions = [[64, 78]]
(a*n+b) | 2^n - 54  with a=7, b=10 : n solutions = [[4, 12]]
(a*n+b) | 2^n - 57  with a=7, b=10 : n solutions = [[25, 45]]
(a*n+b) | 2^n - -60  with a=7, b=11 : n solutions = [[5, 15]]
(a*n+b) | 2^n - -24  with a=7, b=11 : n solutions = [[3, 75]]
(a*n+b) | 2^n - -23  with a=7, b=11 : n solutions = [[4, 16]]
(a*n+b) | 2^n - -16  with a=7, b=11 : n solutions = [[19, 31]]
(a*n+b) | 2^n - 4  with a=7, b=11 : n solutions = [[2, 22]]
(a*n+b) | 2^n - 8  with a=7, b=11 : n solutions = [[3, 7]]
(a*n+b) | 2^n - 11  with a=7, b=11 : n solutions = [[6, 12]]
(a*n+b) | 2^n - 16  with a=7, b=11 : n solutions = [[4, 39]]
(a*n+b) | 2^n - 18  with a=7, b=11 : n solutions = [[21, 36]]
(a*n+b) | 2^n - 32  with a=7, b=11 : n solutions = [[5, 13, 17, 20, 25]]
(a*n+b) | 2^n - 52  with a=7, b=11 : n solutions = [[10, 64]]
(a*n+b) | 2^n - 55  with a=7, b=11 : n solutions = [[4, 8]]
(a*n+b) | 2^n - -58  with a=7, b=12 : n solutions = [[3, 21]]
(a*n+b) | 2^n - -48  with a=7, b=12 : n solutions = [[2, 13]]
(a*n+b) | 2^n - -44  with a=7, b=12 : n solutions = [[6, 24]]
(a*n+b) | 2^n - -32  with a=7, b=12 : n solutions = [[12, 19]]
(a*n+b) | 2^n - -22  with a=7, b=12 : n solutions = [[2, 27]]
(a*n+b) | 2^n - -15  with a=7, b=12 : n solutions = [[5, 67]]
(a*n+b) | 2^n - 4  with a=7, b=12 : n solutions = [[2, 72]]
(a*n+b) | 2^n - 8  with a=7, b=12 : n solutions = [[3, 15, 35, 39, 63]]
(a*n+b) | 2^n - 16  with a=7, b=12 : n solutions = [[4, 28, 40]]
(a*n+b) | 2^n - 17  with a=7, b=12 : n solutions = [[33, 69]]
(a*n+b) | 2^n - 52  with a=7, b=12 : n solutions = [[8, 48]]
(a*n+b) | 2^n - 56  with a=7, b=12 : n solutions = [[2, 4]]
(a*n+b) | 2^n - -36  with a=7, b=13 : n solutions = [[15, 24]]
(a*n+b) | 2^n - -23  with a=7, b=13 : n solutions = [[2, 38]]
(a*n+b) | 2^n - -20  with a=7, b=13 : n solutions = [[8, 9]]
(a*n+b) | 2^n - -10  with a=7, b=13 : n solutions = [[18, 34, 75]]
(a*n+b) | 2^n - -4  with a=7, b=13 : n solutions = [[17, 47]]
(a*n+b) | 2^n - 4  with a=7, b=13 : n solutions = [[2, 7, 25, 26]]
(a*n+b) | 2^n - 16  with a=7, b=13 : n solutions = [[4, 69, 76]]
(a*n+b) | 2^n - 32  with a=7, b=13 : n solutions = [[5, 21, 37, 45, 49, 65]]
(a*n+b) | 2^n - 36  with a=7, b=13 : n solutions = [[16, 28, 36]]
(a*n+b) | 2^n - 49  with a=7, b=13 : n solutions = [[8, 46]]
(a*n+b) | 2^n - -27  with a=7, b=14 : n solutions = [[3, 9]]
(a*n+b) | 2^n - -24  with a=7, b=14 : n solutions = [[2, 8]]
(a*n+b) | 2^n - -20  with a=7, b=14 : n solutions = [[12, 39]]
(a*n+b) | 2^n - -17  with a=7, b=14 : n solutions = [[5, 23]]
(a*n+b) | 2^n - 2  with a=7, b=14 : n solutions = [[7, 13, 31, 37, 49, 55, 67]]
(a*n+b) | 2^n - 4  with a=7, b=14 : n solutions = [[2, 50, 74]]
(a*n+b) | 2^n - 8  with a=7, b=14 : n solutions = [[3, 6, 63]]
(a*n+b) | 2^n - 16  with a=7, b=14 : n solutions = [[4, 10, 16, 22, 28, 34, 46, 64, 70, 76]]
(a*n+b) | 2^n - 32  with a=7, b=14 : n solutions = [[2, 5, 14, 26]]
(a*n+b) | 2^n - 43  with a=7, b=14 : n solutions = [[3, 15]]
(a*n+b) | 2^n - 46  with a=7, b=14 : n solutions = [[8, 11]]
(a*n+b) | 2^n - -41  with a=7, b=15 : n solutions = [[24, 50]]
(a*n+b) | 2^n - -32  with a=7, b=15 : n solutions = [[35, 53, 55]]
(a*n+b) | 2^n - -28  with a=7, b=15 : n solutions = [[3, 8]]
(a*n+b) | 2^n - -10  with a=7, b=15 : n solutions = [[28, 69]]
(a*n+b) | 2^n - -8  with a=7, b=15 : n solutions = [[37, 38]]
(a*n+b) | 2^n - 4  with a=7, b=15 : n solutions = [[2, 10, 16]]
(a*n+b) | 2^n - 8  with a=7, b=15 : n solutions = [[3, 15, 27, 31, 75]]
(a*n+b) | 2^n - 16  with a=7, b=15 : n solutions = [[4, 43, 46, 60]]
(a*n+b) | 2^n - 32  with a=7, b=15 : n solutions = [[5, 45, 47]]
(a*n+b) | 2^n - 44  with a=7, b=15 : n solutions = [[3, 9]]
(a*n+b) | 2^n - -56  with a=7, b=16 : n solutions = [[2, 20]]
(a*n+b) | 2^n - -47  with a=7, b=16 : n solutions = [[13, 43]]
(a*n+b) | 2^n - -32  with a=7, b=16 : n solutions = [[8, 14]]
(a*n+b) | 2^n - -8  with a=7, b=16 : n solutions = [[10, 36]]
(a*n+b) | 2^n - -6  with a=7, b=16 : n solutions = [[21, 69]]
(a*n+b) | 2^n - -4  with a=7, b=16 : n solutions = [[12, 28]]
(a*n+b) | 2^n - 4  with a=7, b=16 : n solutions = [[2, 30, 31, 42, 62]]
(a*n+b) | 2^n - 8  with a=7, b=16 : n solutions = [[3, 47]]
(a*n+b) | 2^n - 16  with a=7, b=16 : n solutions = [[4, 32, 40]]
(a*n+b) | 2^n - 32  with a=7, b=16 : n solutions = [[5, 77]]
(a*n+b) | 2^n - 60  with a=7, b=16 : n solutions = [[4, 13, 39]]
(a*n+b) | 2^n - -27  with a=7, b=17 : n solutions = [[2, 20]]
(a*n+b) | 2^n - -20  with a=7, b=17 : n solutions = [[5, 10, 11]]
(a*n+b) | 2^n - -16  with a=7, b=17 : n solutions = [[13, 45, 48]]
(a*n+b) | 2^n - 4  with a=7, b=17 : n solutions = [[2, 16, 34, 62]]
(a*n+b) | 2^n - 8  with a=7, b=17 : n solutions = [[3, 33, 59]]
(a*n+b) | 2^n - 16  with a=7, b=17 : n solutions = [[4, 22, 64]]
(a*n+b) | 2^n - 32  with a=7, b=17 : n solutions = [[5, 9, 41, 53]]
(a*n+b) | 2^n - -37  with a=7, b=18 : n solutions = [[17, 27]]
(a*n+b) | 2^n - 4  with a=7, b=18 : n solutions = [[2, 6]]
(a*n+b) | 2^n - 8  with a=7, b=18 : n solutions = [[3, 38]]
(a*n+b) | 2^n - 16  with a=7, b=18 : n solutions = [[4, 12, 16, 19, 24]]
(a*n+b) | 2^n - 26  with a=7, b=18 : n solutions = [[9, 63]]
(a*n+b) | 2^n - 32  with a=7, b=18 : n solutions = [[5, 29]]
(a*n+b) | 2^n - 36  with a=7, b=18 : n solutions = [[2, 73]]
(a*n+b) | 2^n - -58  with a=7, b=19 : n solutions = [[6, 13, 73, 77]]
(a*n+b) | 2^n - -44  with a=7, b=19 : n solutions = [[8, 10, 48]]
(a*n+b) | 2^n - -32  with a=7, b=19 : n solutions = [[3, 55]]
(a*n+b) | 2^n - -29  with a=7, b=19 : n solutions = [[2, 20]]
(a*n+b) | 2^n - 4  with a=7, b=19 : n solutions = [[2, 14, 34, 38, 62]]
(a*n+b) | 2^n - 8  with a=7, b=19 : n solutions = [[3, 39]]
(a*n+b) | 2^n - 32  with a=7, b=19 : n solutions = [[5, 11, 15, 35, 51, 53, 59]]
(a*n+b) | 2^n - 40  with a=7, b=19 : n solutions = [[19, 50]]
(a*n+b) | 2^n - -56  with a=7, b=20 : n solutions = [[10, 28]]
(a*n+b) | 2^n - -18  with a=7, b=20 : n solutions = [[14, 23]]
(a*n+b) | 2^n - -5  with a=7, b=20 : n solutions = [[17, 33]]
(a*n+b) | 2^n - 2  with a=7, b=20 : n solutions = [[6, 25]]
(a*n+b) | 2^n - 8  with a=7, b=20 : n solutions = [[3, 75]]
(a*n+b) | 2^n - 16  with a=7, b=20 : n solutions = [[4, 36, 44, 48, 64]]
(a*n+b) | 2^n - 18  with a=7, b=20 : n solutions = [[15, 27, 35]]
(a*n+b) | 2^n - 32  with a=7, b=20 : n solutions = [[5, 56]]
(a*n+b) | 2^n - 34  with a=7, b=20 : n solutions = [[10, 22]]
(a*n+b) | 2^n - -33  with a=7, b=21 : n solutions = [[4, 16]]
(a*n+b) | 2^n - -10  with a=7, b=21 : n solutions = [[11, 38]]
(a*n+b) | 2^n - 1  with a=7, b=21 : n solutions = [[6, 12, 30, 36, 48, 54, 66]]
(a*n+b) | 2^n - 4  with a=7, b=21 : n solutions = [[2, 62]]
(a*n+b) | 2^n - 8  with a=7, b=21 : n solutions = [[3, 9, 15, 21, 27, 33, 63, 69, 75]]
(a*n+b) | 2^n - 16  with a=7, b=21 : n solutions = [[4, 13, 25]]
(a*n+b) | 2^n - 32  with a=7, b=21 : n solutions = [[5, 17, 29, 77]]
(a*n+b) | 2^n - 58  with a=7, b=21 : n solutions = [[7, 43]]
(a*n+b) | 2^n - -58  with a=7, b=22 : n solutions = [[17, 47]]
(a*n+b) | 2^n - -56  with a=7, b=22 : n solutions = [[8, 14]]
(a*n+b) | 2^n - -32  with a=7, b=22 : n solutions = [[2, 38, 58]]
(a*n+b) | 2^n - -16  with a=7, b=22 : n solutions = [[34, 52, 54]]
(a*n+b) | 2^n - -4  with a=7, b=22 : n solutions = [[36, 37]]
(a*n+b) | 2^n - 2  with a=7, b=22 : n solutions = [[9, 15]]
(a*n+b) | 2^n - 4  with a=7, b=22 : n solutions = [[2, 26, 74]]
(a*n+b) | 2^n - 8  with a=7, b=22 : n solutions = [[3, 42, 45, 59]]
(a*n+b) | 2^n - 16  with a=7, b=22 : n solutions = [[4, 44, 46]]
(a*n+b) | 2^n - -33  with a=7, b=23 : n solutions = [[2, 24]]
(a*n+b) | 2^n - -32  with a=7, b=23 : n solutions = [[59, 71]]
(a*n+b) | 2^n - -16  with a=7, b=23 : n solutions = [[7, 13]]
(a*n+b) | 2^n - -4  with a=7, b=23 : n solutions = [[9, 35]]
(a*n+b) | 2^n - -3  with a=7, b=23 : n solutions = [[20, 68]]
(a*n+b) | 2^n - 2  with a=7, b=23 : n solutions = [[29, 30, 41, 61]]
(a*n+b) | 2^n - 4  with a=7, b=23 : n solutions = [[2, 46]]
(a*n+b) | 2^n - 8  with a=7, b=23 : n solutions = [[3, 39]]
(a*n+b) | 2^n - 16  with a=7, b=23 : n solutions = [[4, 76]]
(a*n+b) | 2^n - 30  with a=7, b=23 : n solutions = [[12, 38]]
(a*n+b) | 2^n - 32  with a=7, b=23 : n solutions = [[5, 21, 33]]
(a*n+b) | 2^n - 48  with a=7, b=23 : n solutions = [[11, 23]]
(a*n+b) | 2^n - -56  with a=7, b=24 : n solutions = [[18, 34]]
(a*n+b) | 2^n - -34  with a=7, b=24 : n solutions = [[2, 69]]
(a*n+b) | 2^n - -10  with a=7, b=24 : n solutions = [[9, 10]]
(a*n+b) | 2^n - -8  with a=7, b=24 : n solutions = [[12, 44, 47]]
(a*n+b) | 2^n - 2  with a=7, b=24 : n solutions = [[15, 33, 61]]
(a*n+b) | 2^n - 4  with a=7, b=24 : n solutions = [[2, 58]]
(a*n+b) | 2^n - 8  with a=7, b=24 : n solutions = [[3, 21, 63]]
(a*n+b) | 2^n - 16  with a=7, b=24 : n solutions = [[4, 8, 40, 52]]
(a*n+b) | 2^n - 36  with a=7, b=24 : n solutions = [[14, 28]]
(a*n+b) | 2^n - 38  with a=7, b=24 : n solutions = [[26, 27]]
(a*n+b) | 2^n - -44  with a=7, b=25 : n solutions = [[13, 21]]
(a*n+b) | 2^n - 4  with a=7, b=25 : n solutions = [[2, 37]]
(a*n+b) | 2^n - 8  with a=7, b=25 : n solutions = [[3, 11, 15, 18, 23]]
(a*n+b) | 2^n - 13  with a=7, b=25 : n solutions = [[8, 62]]
(a*n+b) | 2^n - 16  with a=7, b=25 : n solutions = [[4, 28]]
(a*n+b) | 2^n - 32  with a=7, b=25 : n solutions = [[5, 17, 25, 41, 45, 49, 57, 59, 61, 63, 65]]
(a*n+b) | 2^n - 54  with a=7, b=25 : n solutions = [[3, 7]]
(a*n+b) | 2^n - -56  with a=7, b=26 : n solutions = [[18, 22, 62]]
(a*n+b) | 2^n - -22  with a=7, b=26 : n solutions = [[7, 9, 47]]
(a*n+b) | 2^n - 2  with a=7, b=26 : n solutions = [[13, 33, 37, 61]]
(a*n+b) | 2^n - 4  with a=7, b=26 : n solutions = [[2, 38]]
(a*n+b) | 2^n - 16  with a=7, b=26 : n solutions = [[4, 14, 34, 50, 52, 58]]
(a*n+b) | 2^n - 32  with a=7, b=26 : n solutions = [[5, 45]]
(a*n+b) | 2^n - 44  with a=7, b=26 : n solutions = [[2, 55]]
(a*n+b) | 2^n - 46  with a=7, b=26 : n solutions = [[21, 32]]
(a*n+b) | 2^n - -40  with a=7, b=27 : n solutions = [[3, 75]]
(a*n+b) | 2^n - -32  with a=7, b=27 : n solutions = [[11, 19, 65]]
(a*n+b) | 2^n - 4  with a=7, b=27 : n solutions = [[2, 74]]
(a*n+b) | 2^n - 8  with a=7, b=27 : n solutions = [[3, 43, 47, 63]]
(a*n+b) | 2^n - 9  with a=7, b=27 : n solutions = [[14, 26, 34]]
(a*n+b) | 2^n - 16  with a=7, b=27 : n solutions = [[4, 55]]
(a*n+b) | 2^n - 32  with a=7, b=27 : n solutions = [[5, 15, 33, 69]]
(a*n+b) | 2^n - 50  with a=7, b=27 : n solutions = [[13, 57]]
(a*n+b) | 2^n - 52  with a=7, b=27 : n solutions = [[7, 30, 49]]
(a*n+b) | 2^n - -54  with a=7, b=28 : n solutions = [[10, 58]]
(a*n+b) | 2^n - -52  with a=7, b=28 : n solutions = [[11, 17, 71]]
(a*n+b) | 2^n - -48  with a=7, b=28 : n solutions = [[12, 21]]
(a*n+b) | 2^n - 4  with a=7, b=28 : n solutions = [[2, 8, 14, 26, 32, 62, 74]]
(a*n+b) | 2^n - 8  with a=7, b=28 : n solutions = [[3, 24]]
(a*n+b) | 2^n - 16  with a=7, b=28 : n solutions = [[4, 16, 76]]
(a*n+b) | 2^n - 32  with a=7, b=28 : n solutions = [[5, 23, 41]]
(a*n+b) | 2^n - 46  with a=7, b=28 : n solutions = [[2, 38]]
(a*n+b) | 2^n - 57  with a=7, b=28 : n solutions = [[3, 9]]
(a*n+b) | 2^n - -56  with a=7, b=29 : n solutions = [[17, 22, 29, 65]]
(a*n+b) | 2^n - -38  with a=7, b=29 : n solutions = [[64, 75]]
(a*n+b) | 2^n - -29  with a=7, b=29 : n solutions = [[16, 46]]
(a*n+b) | 2^n - -8  with a=7, b=29 : n solutions = [[33, 51]]
(a*n+b) | 2^n - -2  with a=7, b=29 : n solutions = [[35, 36]]
(a*n+b) | 2^n - 1  with a=7, b=29 : n solutions = [[8, 14]]
(a*n+b) | 2^n - 4  with a=7, b=29 : n solutions = [[2, 41, 44, 58]]
(a*n+b) | 2^n - 8  with a=7, b=29 : n solutions = [[3, 43, 45]]
(a*n+b) | 2^n - 32  with a=7, b=29 : n solutions = [[5, 13]]
(a*n+b) | 2^n - 34  with a=7, b=29 : n solutions = [[10, 11]]
(a*n+b) | 2^n - 58  with a=7, b=29 : n solutions = [[3, 52]]
(a*n+b) | 2^n - -16  with a=7, b=30 : n solutions = [[58, 70]]
(a*n+b) | 2^n - -8  with a=7, b=30 : n solutions = [[6, 12]]
(a*n+b) | 2^n - 8  with a=7, b=30 : n solutions = [[3, 75]]
(a*n+b) | 2^n - 15  with a=7, b=30 : n solutions = [[11, 37]]
(a*n+b) | 2^n - 16  with a=7, b=30 : n solutions = [[4, 20, 32]]
(a*n+b) | 2^n - 24  with a=7, b=30 : n solutions = [[10, 22]]
(a*n+b) | 2^n - 32  with a=7, b=30 : n solutions = [[5, 25]]
(a*n+b) | 2^n - 47  with a=7, b=30 : n solutions = [[9, 47]]
(a*n+b) | 2^n - -56  with a=8, b=-14 : n solutions = [[2, 4, 51, 58]]
(a*n+b) | 2^n - -52  with a=8, b=-14 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -46  with a=8, b=-14 : n solutions = [[2, 5]]
(a*n+b) | 2^n - -44  with a=8, b=-14 : n solutions = [[2, 8]]
(a*n+b) | 2^n - -42  with a=8, b=-14 : n solutions = [[2, 3, 23]]
(a*n+b) | 2^n - -40  with a=8, b=-14 : n solutions = [[2, 7]]
(a*n+b) | 2^n - -38  with a=8, b=-14 : n solutions = [[2, 4, 6, 22]]
(a*n+b) | 2^n - -34  with a=8, b=-14 : n solutions = [[2, 65, 75]]
(a*n+b) | 2^n - -32  with a=8, b=-14 : n solutions = [[2, 3, 10]]
(a*n+b) | 2^n - -26  with a=8, b=-14 : n solutions = [[2, 45]]
(a*n+b) | 2^n - -24  with a=8, b=-14 : n solutions = [[2, 11]]
(a*n+b) | 2^n - -22  with a=8, b=-14 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -20  with a=8, b=-14 : n solutions = [[2, 4, 5, 21]]
(a*n+b) | 2^n - -14  with a=8, b=-14 : n solutions = [[2, 16]]
(a*n+b) | 2^n - -12  with a=8, b=-14 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -10  with a=8, b=-14 : n solutions = [[2, 9]]
(a*n+b) | 2^n - -8  with a=8, b=-14 : n solutions = [[2, 53]]
(a*n+b) | 2^n - -4  with a=8, b=-14 : n solutions = [[2, 6, 12, 26, 36, 50, 62]]
(a*n+b) | 2^n - -2  with a=8, b=-14 : n solutions = [[2, 3, 4]]
(a*n+b) | 2^n - 2  with a=8, b=-14 : n solutions = [[2, 7, 13, 73]]
(a*n+b) | 2^n - 4  with a=8, b=-14 : n solutions = [[2, 20, 24, 30, 60, 66, 72]]
(a*n+b) | 2^n - 6  with a=8, b=-14 : n solutions = [[2, 5, 8]]
(a*n+b) | 2^n - 8  with a=8, b=-14 : n solutions = [[2, 3, 43]]
(a*n+b) | 2^n - 14  with a=8, b=-14 : n solutions = [[2, 15]]
(a*n+b) | 2^n - 16  with a=8, b=-14 : n solutions = [[2, 4, 28]]
(a*n+b) | 2^n - 18  with a=8, b=-14 : n solutions = [[2, 3, 14]]
(a*n+b) | 2^n - 26  with a=8, b=-14 : n solutions = [[2, 19, 48]]
(a*n+b) | 2^n - 28  with a=8, b=-14 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 30  with a=8, b=-14 : n solutions = [[2, 6, 59]]
(a*n+b) | 2^n - 32  with a=8, b=-14 : n solutions = [[2, 5, 25]]
(a*n+b) | 2^n - 34  with a=8, b=-14 : n solutions = [[2, 4, 10]]
(a*n+b) | 2^n - 38  with a=8, b=-14 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 40  with a=8, b=-14 : n solutions = [[2, 27]]
(a*n+b) | 2^n - 44  with a=8, b=-14 : n solutions = [[2, 7, 17]]
(a*n+b) | 2^n - 48  with a=8, b=-14 : n solutions = [[2, 3, 9]]
(a*n+b) | 2^n - 50  with a=8, b=-14 : n solutions = [[2, 11]]
(a*n+b) | 2^n - 52  with a=8, b=-14 : n solutions = [[2, 4, 40]]
(a*n+b) | 2^n - 56  with a=8, b=-14 : n solutions = [[2, 8]]
(a*n+b) | 2^n - 58  with a=8, b=-14 : n solutions = [[2, 3, 5]]
(a*n+b) | 2^n - -50  with a=8, b=-13 : n solutions = [[2, 8, 14]]
(a*n+b) | 2^n - -47  with a=8, b=-13 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -44  with a=8, b=-13 : n solutions = [[2, 7]]
(a*n+b) | 2^n - -41  with a=8, b=-13 : n solutions = [[2, 4, 6]]
(a*n+b) | 2^n - -22  with a=8, b=-13 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -20  with a=8, b=-13 : n solutions = [[2, 19]]
(a*n+b) | 2^n - -14  with a=8, b=-13 : n solutions = [[2, 3, 16]]
(a*n+b) | 2^n - -12  with a=8, b=-13 : n solutions = [[22, 51]]
(a*n+b) | 2^n - -11  with a=8, b=-13 : n solutions = [[2, 46]]
(a*n+b) | 2^n - -5  with a=8, b=-13 : n solutions = [[2, 33, 39]]
(a*n+b) | 2^n - -3  with a=8, b=-13 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 1  with a=8, b=-13 : n solutions = [[2, 8, 56]]
(a*n+b) | 2^n - 2  with a=8, b=-13 : n solutions = [[13, 21]]
(a*n+b) | 2^n - 4  with a=8, b=-13 : n solutions = [[2, 26]]
(a*n+b) | 2^n - 11  with a=8, b=-13 : n solutions = [[53, 70]]
(a*n+b) | 2^n - 13  with a=8, b=-13 : n solutions = [[2, 18]]
(a*n+b) | 2^n - 16  with a=8, b=-13 : n solutions = [[2, 4, 76]]
(a*n+b) | 2^n - 19  with a=8, b=-13 : n solutions = [[2, 3, 10]]
(a*n+b) | 2^n - 25  with a=8, b=-13 : n solutions = [[2, 20]]
(a*n+b) | 2^n - 29  with a=8, b=-13 : n solutions = [[6, 12]]
(a*n+b) | 2^n - 31  with a=8, b=-13 : n solutions = [[2, 64]]
(a*n+b) | 2^n - 32  with a=8, b=-13 : n solutions = [[5, 23, 41]]
(a*n+b) | 2^n - 40  with a=8, b=-13 : n solutions = [[2, 9]]
(a*n+b) | 2^n - 49  with a=8, b=-13 : n solutions = [[2, 14]]
(a*n+b) | 2^n - 52  with a=8, b=-13 : n solutions = [[2, 3, 8, 61]]
(a*n+b) | 2^n - 59  with a=8, b=-13 : n solutions = [[5, 59]]
(a*n+b) | 2^n - -56  with a=8, b=-12 : n solutions = [[2, 8]]
(a*n+b) | 2^n - -52  with a=8, b=-12 : n solutions = [[2, 3, 5]]
(a*n+b) | 2^n - -48  with a=8, b=-12 : n solutions = [[2, 7]]
(a*n+b) | 2^n - -44  with a=8, b=-12 : n solutions = [[2, 4, 6, 24, 42]]
(a*n+b) | 2^n - -40  with a=8, b=-12 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -28  with a=8, b=-12 : n solutions = [[2, 3, 9]]
(a*n+b) | 2^n - -24  with a=8, b=-12 : n solutions = [[2, 4, 5]]
(a*n+b) | 2^n - -20  with a=8, b=-12 : n solutions = [[2, 12]]
(a*n+b) | 2^n - -16  with a=8, b=-12 : n solutions = [[2, 3, 14, 34, 74]]
(a*n+b) | 2^n - -12  with a=8, b=-12 : n solutions = [[2, 19]]
(a*n+b) | 2^n - -8  with a=8, b=-12 : n solutions = [[2, 6, 18, 30, 66]]
(a*n+b) | 2^n - -4  with a=8, b=-12 : n solutions = [[2, 3, 4, 7, 8, 11, 16, 20, 23, 28, 31, 32, 35, 43, 52, 55, 56, 67, 71, 76]]
(a*n+b) | 2^n - 4  with a=8, b=-12 : n solutions = [[2, 5, 10, 13, 17, 22, 25, 37, 38, 41, 46, 50, 53, 58, 65, 70, 77]]
(a*n+b) | 2^n - 8  with a=8, b=-12 : n solutions = [[2, 3, 27, 33, 63]]
(a*n+b) | 2^n - 16  with a=8, b=-12 : n solutions = [[2, 4, 44]]
(a*n+b) | 2^n - 20  with a=8, b=-12 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 28  with a=8, b=-12 : n solutions = [[2, 6]]
(a*n+b) | 2^n - 32  with a=8, b=-12 : n solutions = [[2, 3, 5, 9, 26]]
(a*n+b) | 2^n - 36  with a=8, b=-12 : n solutions = [[2, 4]]
(a*n+b) | 2^n - 40  with a=8, b=-12 : n solutions = [[2, 7]]
(a*n+b) | 2^n - 44  with a=8, b=-12 : n solutions = [[2, 3, 15, 21]]
(a*n+b) | 2^n - 48  with a=8, b=-12 : n solutions = [[2, 8]]
(a*n+b) | 2^n - 56  with a=8, b=-12 : n solutions = [[2, 3, 4]]
(a*n+b) | 2^n - 60  with a=8, b=-12 : n solutions = [[2, 5]]
(a*n+b) | 2^n - -47  with a=8, b=-11 : n solutions = [[4, 6]]
(a*n+b) | 2^n - -41  with a=8, b=-11 : n solutions = [[2, 15]]
(a*n+b) | 2^n - -36  with a=8, b=-11 : n solutions = [[2, 24]]
(a*n+b) | 2^n - -31  with a=8, b=-11 : n solutions = [[2, 3, 11]]
(a*n+b) | 2^n - -26  with a=8, b=-11 : n solutions = [[2, 4, 5]]
(a*n+b) | 2^n - -11  with a=8, b=-11 : n solutions = [[2, 10]]
(a*n+b) | 2^n - -5  with a=8, b=-11 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 4  with a=8, b=-11 : n solutions = [[2, 22]]
(a*n+b) | 2^n - 8  with a=8, b=-11 : n solutions = [[3, 13]]
(a*n+b) | 2^n - 16  with a=8, b=-11 : n solutions = [[4, 12, 16, 44]]
(a*n+b) | 2^n - 22  with a=8, b=-11 : n solutions = [[14, 60]]
(a*n+b) | 2^n - 24  with a=8, b=-11 : n solutions = [[2, 9]]
(a*n+b) | 2^n - 32  with a=8, b=-11 : n solutions = [[5, 29]]
(a*n+b) | 2^n - 34  with a=8, b=-11 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 44  with a=8, b=-11 : n solutions = [[2, 8]]
(a*n+b) | 2^n - 49  with a=8, b=-11 : n solutions = [[2, 64]]
(a*n+b) | 2^n - 58  with a=8, b=-11 : n solutions = [[4, 10]]
(a*n+b) | 2^n - -58  with a=8, b=-10 : n solutions = [[5, 11]]
(a*n+b) | 2^n - -56  with a=8, b=-10 : n solutions = [[2, 7, 34]]
(a*n+b) | 2^n - -50  with a=8, b=-10 : n solutions = [[2, 4, 6]]
(a*n+b) | 2^n - -40  with a=8, b=-10 : n solutions = [[53, 77]]
(a*n+b) | 2^n - -38  with a=8, b=-10 : n solutions = [[2, 14]]
(a*n+b) | 2^n - -32  with a=8, b=-10 : n solutions = [[2, 12]]
(a*n+b) | 2^n - -28  with a=8, b=-10 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -26  with a=8, b=-10 : n solutions = [[2, 10, 43]]
(a*n+b) | 2^n - -20  with a=8, b=-10 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -14  with a=8, b=-10 : n solutions = [[2, 8]]
(a*n+b) | 2^n - -12  with a=8, b=-10 : n solutions = [[6, 15]]
(a*n+b) | 2^n - -6  with a=8, b=-10 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 2  with a=8, b=-10 : n solutions = [[5, 65]]
(a*n+b) | 2^n - 4  with a=8, b=-10 : n solutions = [[2, 50, 56, 68]]
(a*n+b) | 2^n - 16  with a=8, b=-10 : n solutions = [[2, 4, 9]]
(a*n+b) | 2^n - 22  with a=8, b=-10 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 30  with a=8, b=-10 : n solutions = [[57, 58]]
(a*n+b) | 2^n - 32  with a=8, b=-10 : n solutions = [[5, 17, 33]]
(a*n+b) | 2^n - 36  with a=8, b=-10 : n solutions = [[3, 7, 42]]
(a*n+b) | 2^n - 40  with a=8, b=-10 : n solutions = [[2, 8, 18, 51]]
(a*n+b) | 2^n - 46  with a=8, b=-10 : n solutions = [[2, 16, 38]]
(a*n+b) | 2^n - 52  with a=8, b=-10 : n solutions = [[2, 25]]
(a*n+b) | 2^n - -53  with a=8, b=-9 : n solutions = [[4, 6]]
(a*n+b) | 2^n - -52  with a=8, b=-9 : n solutions = [[2, 3]]
(a*n+b) | 2^n - -41  with a=8, b=-9 : n solutions = [[10, 24]]
(a*n+b) | 2^n - -37  with a=8, b=-9 : n solutions = [[3, 27]]
(a*n+b) | 2^n - -33  with a=8, b=-9 : n solutions = [[16, 73]]
(a*n+b) | 2^n - -30  with a=8, b=-9 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -26  with a=8, b=-9 : n solutions = [[18, 54]]
(a*n+b) | 2^n - -17  with a=8, b=-9 : n solutions = [[2, 23]]
(a*n+b) | 2^n - -7  with a=8, b=-9 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 1  with a=8, b=-9 : n solutions = [[5, 28, 30]]
(a*n+b) | 2^n - 4  with a=8, b=-9 : n solutions = [[2, 65]]
(a*n+b) | 2^n - 7  with a=8, b=-9 : n solutions = [[12, 14]]
(a*n+b) | 2^n - 8  with a=8, b=-9 : n solutions = [[3, 9, 17, 63]]
(a*n+b) | 2^n - 23  with a=8, b=-9 : n solutions = [[3, 15]]
(a*n+b) | 2^n - 25  with a=8, b=-9 : n solutions = [[2, 6]]
(a*n+b) | 2^n - 32  with a=8, b=-9 : n solutions = [[2, 5, 20]]
(a*n+b) | 2^n - 39  with a=8, b=-9 : n solutions = [[2, 4]]
(a*n+b) | 2^n - 50  with a=8, b=-9 : n solutions = [[19, 51]]
(a*n+b) | 2^n - 53  with a=8, b=-9 : n solutions = [[2, 3, 44]]
(a*n+b) | 2^n - -56  with a=8, b=-8 : n solutions = [[3, 4, 6, 10, 28, 46]]
(a*n+b) | 2^n - -48  with a=8, b=-8 : n solutions = [[14, 15]]
(a*n+b) | 2^n - -40  with a=8, b=-8 : n solutions = [[3, 12]]
(a*n+b) | 2^n - -32  with a=8, b=-8 : n solutions = [[4, 5, 11]]
(a*n+b) | 2^n - -24  with a=8, b=-8 : n solutions = [[3, 8, 56]]
(a*n+b) | 2^n - -16  with a=8, b=-8 : n solutions = [[6, 7, 19]]
(a*n+b) | 2^n - -8  with a=8, b=-8 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 16  with a=8, b=-8 : n solutions = [[4, 10, 16, 22, 34, 40, 52, 58, 64, 70]]
(a*n+b) | 2^n - 24  with a=8, b=-8 : n solutions = [[3, 6]]
(a*n+b) | 2^n - 32  with a=8, b=-8 : n solutions = [[5, 7, 8, 13, 21, 29, 45, 53, 61, 69, 77]]
(a*n+b) | 2^n - 40  with a=8, b=-8 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 48  with a=8, b=-8 : n solutions = [[11, 12, 51]]
(a*n+b) | 2^n - 56  with a=8, b=-8 : n solutions = [[3, 14]]
(a*n+b) | 2^n - -59  with a=8, b=-7 : n solutions = [[2, 4, 6]]
(a*n+b) | 2^n - -54  with a=8, b=-7 : n solutions = [[28, 70]]
(a*n+b) | 2^n - -34  with a=8, b=-7 : n solutions = [[4, 5, 21]]
(a*n+b) | 2^n - -32  with a=8, b=-7 : n solutions = [[2, 19]]
(a*n+b) | 2^n - -9  with a=8, b=-7 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -2  with a=8, b=-7 : n solutions = [[15, 36, 45, 73, 75, 78]]
(a*n+b) | 2^n - 2  with a=8, b=-7 : n solutions = [[10, 12, 30, 33, 43, 76]]
(a*n+b) | 2^n - 4  with a=8, b=-7 : n solutions = [[2, 14, 74]]
(a*n+b) | 2^n - 8  with a=8, b=-7 : n solutions = [[3, 17]]
(a*n+b) | 2^n - 23  with a=8, b=-7 : n solutions = [[6, 11]]
(a*n+b) | 2^n - 31  with a=8, b=-7 : n solutions = [[2, 25]]
(a*n+b) | 2^n - 40  with a=8, b=-7 : n solutions = [[2, 51]]
(a*n+b) | 2^n - 50  with a=8, b=-7 : n solutions = [[40, 42]]
(a*n+b) | 2^n - 58  with a=8, b=-7 : n solutions = [[2, 38]]
(a*n+b) | 2^n - -56  with a=8, b=-6 : n solutions = [[2, 18, 40]]
(a*n+b) | 2^n - -46  with a=8, b=-6 : n solutions = [[2, 3, 14, 45]]
(a*n+b) | 2^n - -40  with a=8, b=-6 : n solutions = [[13, 51]]
(a*n+b) | 2^n - -36  with a=8, b=-6 : n solutions = [[2, 4, 5]]
(a*n+b) | 2^n - -34  with a=8, b=-6 : n solutions = [[8, 69]]
(a*n+b) | 2^n - -28  with a=8, b=-6 : n solutions = [[3, 50, 57]]
(a*n+b) | 2^n - -16  with a=8, b=-6 : n solutions = [[2, 9]]
(a*n+b) | 2^n - -10  with a=8, b=-6 : n solutions = [[3, 4, 20]]
(a*n+b) | 2^n - -2  with a=8, b=-6 : n solutions = [[5, 11, 25, 35, 49, 61, 79]]
(a*n+b) | 2^n - 2  with a=8, b=-6 : n solutions = [[19, 23, 29, 59, 65, 71]]
(a*n+b) | 2^n - 4  with a=8, b=-6 : n solutions = [[2, 42]]
(a*n+b) | 2^n - 8  with a=8, b=-6 : n solutions = [[3, 27]]
(a*n+b) | 2^n - 16  with a=8, b=-6 : n solutions = [[4, 24]]
(a*n+b) | 2^n - 22  with a=8, b=-6 : n solutions = [[6, 16]]
(a*n+b) | 2^n - 24  with a=8, b=-6 : n solutions = [[2, 8]]
(a*n+b) | 2^n - 26  with a=8, b=-6 : n solutions = [[3, 39]]
(a*n+b) | 2^n - 32  with a=8, b=-6 : n solutions = [[5, 17, 33]]
(a*n+b) | 2^n - 44  with a=8, b=-6 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 46  with a=8, b=-6 : n solutions = [[12, 32]]
(a*n+b) | 2^n - 50  with a=8, b=-6 : n solutions = [[9, 15]]
(a*n+b) | 2^n - -38  with a=8, b=-5 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -25  with a=8, b=-5 : n solutions = [[7, 13]]
(a*n+b) | 2^n - -11  with a=8, b=-5 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -7  with a=8, b=-5 : n solutions = [[2, 15]]
(a*n+b) | 2^n - -6  with a=8, b=-5 : n solutions = [[21, 50]]
(a*n+b) | 2^n - 1  with a=8, b=-5 : n solutions = [[12, 20]]
(a*n+b) | 2^n - 8  with a=8, b=-5 : n solutions = [[3, 75]]
(a*n+b) | 2^n - 16  with a=8, b=-5 : n solutions = [[4, 22, 40]]
(a*n+b) | 2^n - 26  with a=8, b=-5 : n solutions = [[2, 7, 60]]
(a*n+b) | 2^n - 38  with a=8, b=-5 : n solutions = [[36, 39]]
(a*n+b) | 2^n - 43  with a=8, b=-5 : n solutions = [[4, 9, 35]]
(a*n+b) | 2^n - -60  with a=8, b=-4 : n solutions = [[15, 16]]
(a*n+b) | 2^n - -56  with a=8, b=-4 : n solutions = [[2, 20, 38]]
(a*n+b) | 2^n - -52  with a=8, b=-4 : n solutions = [[3, 11]]
(a*n+b) | 2^n - -44  with a=8, b=-4 : n solutions = [[2, 8, 12]]
(a*n+b) | 2^n - -40  with a=8, b=-4 : n solutions = [[4, 5, 10]]
(a*n+b) | 2^n - -32  with a=8, b=-4 : n solutions = [[2, 3, 9, 14, 50]]
(a*n+b) | 2^n - -12  with a=8, b=-4 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -8  with a=8, b=-4 : n solutions = [[2, 13, 33, 73]]
(a*n+b) | 2^n - -4  with a=8, b=-4 : n solutions = [[5, 17, 29, 65]]
(a*n+b) | 2^n - 4  with a=8, b=-4 : n solutions = [[2, 26, 32, 62]]
(a*n+b) | 2^n - 8  with a=8, b=-4 : n solutions = [[3, 43]]
(a*n+b) | 2^n - 16  with a=8, b=-4 : n solutions = [[2, 4, 8, 25]]
(a*n+b) | 2^n - 28  with a=8, b=-4 : n solutions = [[2, 3]]
(a*n+b) | 2^n - 32  with a=8, b=-4 : n solutions = [[5, 11, 53, 77]]
(a*n+b) | 2^n - 36  with a=8, b=-4 : n solutions = [[9, 10, 28]]
(a*n+b) | 2^n - 48  with a=8, b=-4 : n solutions = [[3, 12]]
(a*n+b) | 2^n - -55  with a=8, b=-3 : n solutions = [[3, 33, 75]]
(a*n+b) | 2^n - -42  with a=8, b=-3 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -13  with a=8, b=-3 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 4  with a=8, b=-3 : n solutions = [[2, 12]]
(a*n+b) | 2^n - 8  with a=8, b=-3 : n solutions = [[3, 11, 15, 43]]
(a*n+b) | 2^n - 11  with a=8, b=-3 : n solutions = [[13, 59]]
(a*n+b) | 2^n - 16  with a=8, b=-3 : n solutions = [[4, 28]]
(a*n+b) | 2^n - 29  with a=8, b=-3 : n solutions = [[3, 9]]
(a*n+b) | 2^n - 34  with a=8, b=-3 : n solutions = [[14, 77]]
(a*n+b) | 2^n - -48  with a=8, b=-2 : n solutions = [[9, 51, 62]]
(a*n+b) | 2^n - -44  with a=8, b=-2 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -38  with a=8, b=-2 : n solutions = [[2, 69]]
(a*n+b) | 2^n - -36  with a=8, b=-2 : n solutions = [[3, 15]]
(a*n+b) | 2^n - -34  with a=8, b=-2 : n solutions = [[7, 25]]
(a*n+b) | 2^n - -28  with a=8, b=-2 : n solutions = [[6, 33]]
(a*n+b) | 2^n - -20  with a=8, b=-2 : n solutions = [[52, 76]]
(a*n+b) | 2^n - -14  with a=8, b=-2 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -6  with a=8, b=-2 : n solutions = [[5, 14]]
(a*n+b) | 2^n - 2  with a=8, b=-2 : n solutions = [[49, 55, 67]]
(a*n+b) | 2^n - 8  with a=8, b=-2 : n solutions = [[3, 8]]
(a*n+b) | 2^n - 16  with a=8, b=-2 : n solutions = [[4, 16, 32]]
(a*n+b) | 2^n - 18  with a=8, b=-2 : n solutions = [[2, 6, 41]]
(a*n+b) | 2^n - 20  with a=8, b=-2 : n solutions = [[7, 17, 50]]
(a*n+b) | 2^n - 32  with a=8, b=-2 : n solutions = [[2, 5, 13]]
(a*n+b) | 2^n - 34  with a=8, b=-2 : n solutions = [[22, 34]]
(a*n+b) | 2^n - 38  with a=8, b=-2 : n solutions = [[19, 26]]
(a*n+b) | 2^n - 46  with a=8, b=-2 : n solutions = [[2, 4, 23, 40]]
(a*n+b) | 2^n - 54  with a=8, b=-2 : n solutions = [[12, 54]]
(a*n+b) | 2^n - -58  with a=8, b=-1 : n solutions = [[63, 73]]
(a*n+b) | 2^n - -56  with a=8, b=-1 : n solutions = [[2, 9]]
(a*n+b) | 2^n - -46  with a=8, b=-1 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -15  with a=8, b=-1 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -13  with a=8, b=-1 : n solutions = [[17, 53]]
(a*n+b) | 2^n - 4  with a=8, b=-1 : n solutions = [[2, 8, 16, 62]]
(a*n+b) | 2^n - 16  with a=8, b=-1 : n solutions = [[4, 19]]
(a*n+b) | 2^n - 25  with a=8, b=-1 : n solutions = [[18, 50]]
(a*n+b) | 2^n - 32  with a=8, b=-1 : n solutions = [[5, 35, 41]]
(a*n+b) | 2^n - 47  with a=8, b=-1 : n solutions = [[4, 11, 25]]
(a*n+b) | 2^n - 57  with a=8, b=-1 : n solutions = [[57, 79]]
(a*n+b) | 2^n - -48  with a=8, b=0 : n solutions = [[4, 5, 26]]
(a*n+b) | 2^n - -40  with a=8, b=0 : n solutions = [[3, 7]]
(a*n+b) | 2^n - -32  with a=8, b=0 : n solutions = [[6, 12, 17]]
(a*n+b) | 2^n - -16  with a=8, b=0 : n solutions = [[3, 4, 10]]
(a*n+b) | 2^n - 8  with a=8, b=0 : n solutions = [[3, 9, 15, 21, 33, 39, 51, 57, 63, 69]]
(a*n+b) | 2^n - 16  with a=8, b=0 : n solutions = [[4, 6, 7]]
(a*n+b) | 2^n - 32  with a=8, b=0 : n solutions = [[3, 5, 14, 25, 65]]
(a*n+b) | 2^n - 48  with a=8, b=0 : n solutions = [[4, 22, 23]]
(a*n+b) | 2^n - -50  with a=8, b=1 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -43  with a=8, b=1 : n solutions = [[7, 19]]
(a*n+b) | 2^n - -34  with a=8, b=1 : n solutions = [[6, 68]]
(a*n+b) | 2^n - -32  with a=8, b=1 : n solutions = [[23, 47]]
(a*n+b) | 2^n - -27  with a=8, b=1 : n solutions = [[27, 69]]
(a*n+b) | 2^n - -17  with a=8, b=1 : n solutions = [[3, 4, 20]]
(a*n+b) | 2^n - -1  with a=8, b=1 : n solutions = [[14, 35, 44, 72, 74, 77]]
(a*n+b) | 2^n - 1  with a=8, b=1 : n solutions = [[9, 11, 29, 32, 42, 75]]
(a*n+b) | 2^n - 2  with a=8, b=1 : n solutions = [[13, 73]]
(a*n+b) | 2^n - 4  with a=8, b=1 : n solutions = [[2, 16]]
(a*n+b) | 2^n - 25  with a=8, b=1 : n solutions = [[39, 41]]
(a*n+b) | 2^n - 49  with a=8, b=1 : n solutions = [[4, 38]]
(a*n+b) | 2^n - -52  with a=8, b=2 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -50  with a=8, b=2 : n solutions = [[2, 15, 20, 74]]
(a*n+b) | 2^n - -46  with a=8, b=2 : n solutions = [[7, 66]]
(a*n+b) | 2^n - -44  with a=8, b=2 : n solutions = [[3, 37]]
(a*n+b) | 2^n - -32  with a=8, b=2 : n solutions = [[2, 14]]
(a*n+b) | 2^n - -28  with a=8, b=2 : n solutions = [[17, 39]]
(a*n+b) | 2^n - -20  with a=8, b=2 : n solutions = [[12, 50]]
(a*n+b) | 2^n - -18  with a=8, b=2 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -14  with a=8, b=2 : n solutions = [[2, 49, 56]]
(a*n+b) | 2^n - 4  with a=8, b=2 : n solutions = [[2, 26]]
(a*n+b) | 2^n - 8  with a=8, b=2 : n solutions = [[3, 23]]
(a*n+b) | 2^n - 16  with a=8, b=2 : n solutions = [[4, 16, 32]]
(a*n+b) | 2^n - 32  with a=8, b=2 : n solutions = [[5, 21, 29]]
(a*n+b) | 2^n - 40  with a=8, b=2 : n solutions = [[2, 10]]
(a*n+b) | 2^n - 50  with a=8, b=2 : n solutions = [[4, 33]]
(a*n+b) | 2^n - 58  with a=8, b=2 : n solutions = [[2, 8]]
(a*n+b) | 2^n - 60  with a=8, b=2 : n solutions = [[3, 69]]
(a*n+b) | 2^n - -54  with a=8, b=3 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -47  with a=8, b=3 : n solutions = [[13, 25]]
(a*n+b) | 2^n - -19  with a=8, b=3 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -3  with a=8, b=3 : n solutions = [[20, 49]]
(a*n+b) | 2^n - 4  with a=8, b=3 : n solutions = [[2, 74]]
(a*n+b) | 2^n - 8  with a=8, b=3 : n solutions = [[3, 21, 39]]
(a*n+b) | 2^n - 13  with a=8, b=3 : n solutions = [[6, 59]]
(a*n+b) | 2^n - 19  with a=8, b=3 : n solutions = [[35, 38]]
(a*n+b) | 2^n - 35  with a=8, b=3 : n solutions = [[3, 40]]
(a*n+b) | 2^n - -56  with a=8, b=4 : n solutions = [[2, 4, 5, 22]]
(a*n+b) | 2^n - -52  with a=8, b=4 : n solutions = [[7, 38]]
(a*n+b) | 2^n - -44  with a=8, b=4 : n solutions = [[21, 34]]
(a*n+b) | 2^n - -40  with a=8, b=4 : n solutions = [[6, 20]]
(a*n+b) | 2^n - -28  with a=8, b=4 : n solutions = [[19, 37]]
(a*n+b) | 2^n - -20  with a=8, b=4 : n solutions = [[3, 4, 9]]
(a*n+b) | 2^n - -16  with a=8, b=4 : n solutions = [[2, 8, 13, 49]]
(a*n+b) | 2^n - -4  with a=8, b=4 : n solutions = [[12, 32, 72]]
(a*n+b) | 2^n - 4  with a=8, b=4 : n solutions = [[2, 42]]
(a*n+b) | 2^n - 8  with a=8, b=4 : n solutions = [[3, 7, 24]]
(a*n+b) | 2^n - 16  with a=8, b=4 : n solutions = [[4, 10, 52, 76]]
(a*n+b) | 2^n - 24  with a=8, b=4 : n solutions = [[2, 11]]
(a*n+b) | 2^n - 32  with a=8, b=4 : n solutions = [[5, 15, 17]]
(a*n+b) | 2^n - 36  with a=8, b=4 : n solutions = [[3, 18]]
(a*n+b) | 2^n - 44  with a=8, b=4 : n solutions = [[2, 73]]
(a*n+b) | 2^n - 52  with a=8, b=4 : n solutions = [[4, 8, 26]]
(a*n+b) | 2^n - 56  with a=8, b=4 : n solutions = [[9, 43]]
(a*n+b) | 2^n - -58  with a=8, b=5 : n solutions = [[4, 5, 17]]
(a*n+b) | 2^n - -21  with a=8, b=5 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 4  with a=8, b=5 : n solutions = [[2, 10, 14, 42]]
(a*n+b) | 2^n - 8  with a=8, b=5 : n solutions = [[3, 27]]
(a*n+b) | 2^n - 17  with a=8, b=5 : n solutions = [[13, 76]]
(a*n+b) | 2^n - 32  with a=8, b=5 : n solutions = [[5, 23, 25, 41, 47, 49, 61, 65]]
(a*n+b) | 2^n - 46  with a=8, b=5 : n solutions = [[2, 21]]
(a*n+b) | 2^n - 53  with a=8, b=5 : n solutions = [[4, 18, 28]]
(a*n+b) | 2^n - 58  with a=8, b=5 : n solutions = [[48, 54]]
(a*n+b) | 2^n - -60  with a=8, b=6 : n solutions = [[4, 5]]
(a*n+b) | 2^n - -58  with a=8, b=6 : n solutions = [[7, 13]]
(a*n+b) | 2^n - -46  with a=8, b=6 : n solutions = [[20, 69]]
(a*n+b) | 2^n - -24  with a=8, b=6 : n solutions = [[8, 50, 61]]
(a*n+b) | 2^n - -22  with a=8, b=6 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -18  with a=8, b=6 : n solutions = [[2, 14]]
(a*n+b) | 2^n - -14  with a=8, b=6 : n solutions = [[5, 32]]
(a*n+b) | 2^n - -10  with a=8, b=6 : n solutions = [[51, 75]]
(a*n+b) | 2^n - 4  with a=8, b=6 : n solutions = [[2, 7]]
(a*n+b) | 2^n - 8  with a=8, b=6 : n solutions = [[3, 15, 31]]
(a*n+b) | 2^n - 10  with a=8, b=6 : n solutions = [[6, 16, 49]]
(a*n+b) | 2^n - 16  with a=8, b=6 : n solutions = [[4, 12]]
(a*n+b) | 2^n - 32  with a=8, b=6 : n solutions = [[5, 29]]
(a*n+b) | 2^n - 44  with a=8, b=6 : n solutions = [[9, 19]]
(a*n+b) | 2^n - 54  with a=8, b=6 : n solutions = [[4, 58, 76]]
(a*n+b) | 2^n - -46  with a=8, b=7 : n solutions = [[6, 29, 37]]
(a*n+b) | 2^n - -42  with a=8, b=7 : n solutions = [[2, 11]]
(a*n+b) | 2^n - -29  with a=8, b=7 : n solutions = [[62, 72]]
(a*n+b) | 2^n - -23  with a=8, b=7 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 2  with a=8, b=7 : n solutions = [[7, 15, 61]]
(a*n+b) | 2^n - 8  with a=8, b=7 : n solutions = [[3, 18]]
(a*n+b) | 2^n - 16  with a=8, b=7 : n solutions = [[4, 34, 40]]
(a*n+b) | 2^n - -56  with a=8, b=8 : n solutions = [[3, 14, 18]]
(a*n+b) | 2^n - -48  with a=8, b=8 : n solutions = [[6, 9, 69]]
(a*n+b) | 2^n - -32  with a=8, b=8 : n solutions = [[8, 10, 19, 33]]
(a*n+b) | 2^n - -24  with a=8, b=8 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -16  with a=8, b=8 : n solutions = [[5, 16]]
(a*n+b) | 2^n - 8  with a=8, b=8 : n solutions = [[3, 6]]
(a*n+b) | 2^n - 16  with a=8, b=8 : n solutions = [[4, 13, 24, 64]]
(a*n+b) | 2^n - 32  with a=8, b=8 : n solutions = [[5, 9, 11, 17, 29, 30, 35, 41, 65, 77]]
(a*n+b) | 2^n - 40  with a=8, b=8 : n solutions = [[3, 8, 12, 26]]
(a*n+b) | 2^n - 48  with a=8, b=8 : n solutions = [[45, 46]]
(a*n+b) | 2^n - 56  with a=8, b=8 : n solutions = [[4, 10]]
(a*n+b) | 2^n - -58  with a=8, b=9 : n solutions = [[3, 57]]
(a*n+b) | 2^n - -25  with a=8, b=9 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -17  with a=8, b=9 : n solutions = [[5, 67]]
(a*n+b) | 2^n - -16  with a=8, b=9 : n solutions = [[22, 46]]
(a*n+b) | 2^n - 1  with a=8, b=9 : n solutions = [[12, 72]]
(a*n+b) | 2^n - 32  with a=8, b=9 : n solutions = [[5, 29]]
(a*n+b) | 2^n - 56  with a=8, b=9 : n solutions = [[13, 21, 23]]
(a*n+b) | 2^n - -56  with a=8, b=10 : n solutions = [[10, 27]]
(a*n+b) | 2^n - -38  with a=8, b=10 : n solutions = [[12, 26, 29]]
(a*n+b) | 2^n - -26  with a=8, b=10 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -22  with a=8, b=10 : n solutions = [[2, 36]]
(a*n+b) | 2^n - -14  with a=8, b=10 : n solutions = [[16, 38]]
(a*n+b) | 2^n - -10  with a=8, b=10 : n solutions = [[11, 49]]
(a*n+b) | 2^n - 4  with a=8, b=10 : n solutions = [[2, 22]]
(a*n+b) | 2^n - 8  with a=8, b=10 : n solutions = [[3, 15, 31]]
(a*n+b) | 2^n - 16  with a=8, b=10 : n solutions = [[4, 20, 28]]
(a*n+b) | 2^n - 30  with a=8, b=10 : n solutions = [[2, 68]]
(a*n+b) | 2^n - 34  with a=8, b=10 : n solutions = [[8, 10]]
(a*n+b) | 2^n - 36  with a=8, b=10 : n solutions = [[14, 18]]
(a*n+b) | 2^n - 56  with a=8, b=10 : n solutions = [[2, 19]]
(a*n+b) | 2^n - 58  with a=8, b=10 : n solutions = [[4, 41]]
(a*n+b) | 2^n - -54  with a=8, b=11 : n solutions = [[6, 25]]
(a*n+b) | 2^n - -50  with a=8, b=11 : n solutions = [[2, 50, 56]]
(a*n+b) | 2^n - -44  with a=8, b=11 : n solutions = [[8, 32]]
(a*n+b) | 2^n - -27  with a=8, b=11 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 4  with a=8, b=11 : n solutions = [[2, 20, 38]]
(a*n+b) | 2^n - 31  with a=8, b=11 : n solutions = [[2, 8, 40]]
(a*n+b) | 2^n - 32  with a=8, b=11 : n solutions = [[5, 47]]
(a*n+b) | 2^n - 43  with a=8, b=11 : n solutions = [[3, 43]]
(a*n+b) | 2^n - 58  with a=8, b=11 : n solutions = [[2, 51]]
(a*n+b) | 2^n - -56  with a=8, b=12 : n solutions = [[6, 17, 55]]
(a*n+b) | 2^n - -52  with a=8, b=12 : n solutions = [[2, 11]]
(a*n+b) | 2^n - -48  with a=8, b=12 : n solutions = [[8, 47, 61]]
(a*n+b) | 2^n - -44  with a=8, b=12 : n solutions = [[13, 43, 56]]
(a*n+b) | 2^n - -28  with a=8, b=12 : n solutions = [[3, 4, 21]]
(a*n+b) | 2^n - -20  with a=8, b=12 : n solutions = [[5, 19]]
(a*n+b) | 2^n - -8  with a=8, b=12 : n solutions = [[7, 12, 48]]
(a*n+b) | 2^n - 4  with a=8, b=12 : n solutions = [[2, 6, 23]]
(a*n+b) | 2^n - 8  with a=8, b=12 : n solutions = [[3, 9, 51, 75]]
(a*n+b) | 2^n - 16  with a=8, b=12 : n solutions = [[4, 14, 16]]
(a*n+b) | 2^n - 28  with a=8, b=12 : n solutions = [[8, 42]]
(a*n+b) | 2^n - 32  with a=8, b=12 : n solutions = [[2, 5, 15, 45]]
(a*n+b) | 2^n - 44  with a=8, b=12 : n solutions = [[3, 57]]
(a*n+b) | 2^n - 52  with a=8, b=12 : n solutions = [[24, 50, 78]]
(a*n+b) | 2^n - 60  with a=8, b=12 : n solutions = [[2, 4, 7]]
(a*n+b) | 2^n - -58  with a=8, b=13 : n solutions = [[6, 63]]
(a*n+b) | 2^n - -46  with a=8, b=13 : n solutions = [[12, 18, 23]]
(a*n+b) | 2^n - -43  with a=8, b=13 : n solutions = [[30, 49]]
(a*n+b) | 2^n - -29  with a=8, b=13 : n solutions = [[3, 4, 16]]
(a*n+b) | 2^n - 2  with a=8, b=13 : n solutions = [[9, 13, 41]]
(a*n+b) | 2^n - 4  with a=8, b=13 : n solutions = [[2, 26]]
(a*n+b) | 2^n - 16  with a=8, b=13 : n solutions = [[4, 22, 24, 40, 46, 48, 60, 64]]
(a*n+b) | 2^n - 29  with a=8, b=13 : n solutions = [[47, 53]]
(a*n+b) | 2^n - 32  with a=8, b=13 : n solutions = [[5, 65, 77]]
(a*n+b) | 2^n - 59  with a=8, b=13 : n solutions = [[7, 37]]
(a*n+b) | 2^n - -58  with a=8, b=14 : n solutions = [[23, 37]]
(a*n+b) | 2^n - -56  with a=8, b=14 : n solutions = [[2, 8]]
(a*n+b) | 2^n - -30  with a=8, b=14 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -12  with a=8, b=14 : n solutions = [[7, 49, 60]]
(a*n+b) | 2^n - 4  with a=8, b=14 : n solutions = [[2, 14, 30]]
(a*n+b) | 2^n - 8  with a=8, b=14 : n solutions = [[3, 11]]
(a*n+b) | 2^n - 16  with a=8, b=14 : n solutions = [[4, 28]]
(a*n+b) | 2^n - 22  with a=8, b=14 : n solutions = [[8, 18]]
(a*n+b) | 2^n - 32  with a=8, b=14 : n solutions = [[5, 41, 45, 77]]
(a*n+b) | 2^n - 40  with a=8, b=14 : n solutions = [[26, 61]]
(a*n+b) | 2^n - -31  with a=8, b=15 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -23  with a=8, b=15 : n solutions = [[5, 28, 36]]
(a*n+b) | 2^n - 1  with a=8, b=15 : n solutions = [[6, 14, 60]]
(a*n+b) | 2^n - 4  with a=8, b=15 : n solutions = [[2, 17]]
(a*n+b) | 2^n - 8  with a=8, b=15 : n solutions = [[3, 33, 39]]
(a*n+b) | 2^n - 32  with a=8, b=15 : n solutions = [[5, 57]]
(a*n+b) | 2^n - -48  with a=8, b=16 : n solutions = [[12, 33]]
(a*n+b) | 2^n - -32  with a=8, b=16 : n solutions = [[3, 4, 10, 11, 20]]
(a*n+b) | 2^n - -16  with a=8, b=16 : n solutions = [[7, 9, 32]]
(a*n+b) | 2^n - 8  with a=8, b=16 : n solutions = [[3, 23, 63]]
(a*n+b) | 2^n - 16  with a=8, b=16 : n solutions = [[4, 8, 16, 28, 29, 40, 64, 76]]
(a*n+b) | 2^n - 32  with a=8, b=16 : n solutions = [[5, 13, 26, 47, 60]]
(a*n+b) | 2^n - 48  with a=8, b=16 : n solutions = [[3, 17]]
(a*n+b) | 2^n - 56  with a=8, b=16 : n solutions = [[7, 35]]
(a*n+b) | 2^n - -43  with a=8, b=17 : n solutions = [[10, 41]]
(a*n+b) | 2^n - -33  with a=8, b=17 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -29  with a=8, b=17 : n solutions = [[2, 56]]
(a*n+b) | 2^n - -8  with a=8, b=17 : n solutions = [[21, 45]]
(a*n+b) | 2^n - 16  with a=8, b=17 : n solutions = [[4, 28]]
(a*n+b) | 2^n - 28  with a=8, b=17 : n solutions = [[12, 20, 22]]
(a*n+b) | 2^n - 37  with a=8, b=17 : n solutions = [[2, 38]]
(a*n+b) | 2^n - -54  with a=8, b=18 : n solutions = [[10, 31]]
(a*n+b) | 2^n - -50  with a=8, b=18 : n solutions = [[42, 43]]
(a*n+b) | 2^n - -34  with a=8, b=18 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -28  with a=8, b=18 : n solutions = [[9, 26]]
(a*n+b) | 2^n - 4  with a=8, b=18 : n solutions = [[2, 14, 30]]
(a*n+b) | 2^n - 8  with a=8, b=18 : n solutions = [[3, 19, 27]]
(a*n+b) | 2^n - 18  with a=8, b=18 : n solutions = [[13, 17]]
(a*n+b) | 2^n - 32  with a=8, b=18 : n solutions = [[5, 38, 53]]
(a*n+b) | 2^n - 34  with a=8, b=18 : n solutions = [[11, 32]]
(a*n+b) | 2^n - -35  with a=8, b=19 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -27  with a=8, b=19 : n solutions = [[5, 24]]
(a*n+b) | 2^n - -25  with a=8, b=19 : n solutions = [[49, 55]]
(a*n+b) | 2^n - -22  with a=8, b=19 : n solutions = [[7, 31]]
(a*n+b) | 2^n - 2  with a=8, b=19 : n solutions = [[19, 37]]
(a*n+b) | 2^n - 16  with a=8, b=19 : n solutions = [[4, 46]]
(a*n+b) | 2^n - 39  with a=8, b=19 : n solutions = [[2, 23]]
(a*n+b) | 2^n - -40  with a=8, b=20 : n solutions = [[9, 24, 64]]
(a*n+b) | 2^n - -36  with a=8, b=20 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -28  with a=8, b=20 : n solutions = [[5, 16, 54]]
(a*n+b) | 2^n - -24  with a=8, b=20 : n solutions = [[7, 46, 60]]
(a*n+b) | 2^n - -4  with a=8, b=20 : n solutions = [[6, 11, 47]]
(a*n+b) | 2^n - 4  with a=8, b=20 : n solutions = [[2, 8, 50, 74]]
(a*n+b) | 2^n - 8  with a=8, b=20 : n solutions = [[3, 13, 15]]
(a*n+b) | 2^n - 16  with a=8, b=20 : n solutions = [[4, 14, 44]]
(a*n+b) | 2^n - 32  with a=8, b=20 : n solutions = [[5, 17, 19, 25, 29, 61]]
(a*n+b) | 2^n - 36  with a=8, b=20 : n solutions = [[12, 57]]
(a*n+b) | 2^n - 52  with a=8, b=20 : n solutions = [[3, 7, 9]]
(a*n+b) | 2^n - -58  with a=8, b=21 : n solutions = [[13, 73]]
(a*n+b) | 2^n - -37  with a=8, b=21 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -29  with a=8, b=21 : n solutions = [[5, 62]]
(a*n+b) | 2^n - -23  with a=8, b=21 : n solutions = [[11, 17, 22]]
(a*n+b) | 2^n - 1  with a=8, b=21 : n solutions = [[8, 12, 40]]
(a*n+b) | 2^n - 8  with a=8, b=21 : n solutions = [[3, 21, 23, 39, 45, 47, 59, 63]]
(a*n+b) | 2^n - 16  with a=8, b=21 : n solutions = [[4, 64, 76]]
(a*n+b) | 2^n - -38  with a=8, b=22 : n solutions = [[3, 4, 50]]
(a*n+b) | 2^n - -34  with a=8, b=22 : n solutions = [[2, 12, 15, 37]]
(a*n+b) | 2^n - -6  with a=8, b=22 : n solutions = [[6, 48, 59]]
(a*n+b) | 2^n - 2  with a=8, b=22 : n solutions = [[13, 29]]
(a*n+b) | 2^n - 4  with a=8, b=22 : n solutions = [[2, 10]]
(a*n+b) | 2^n - 8  with a=8, b=22 : n solutions = [[3, 27]]
(a*n+b) | 2^n - 16  with a=8, b=22 : n solutions = [[4, 40, 44, 76]]
(a*n+b) | 2^n - 20  with a=8, b=22 : n solutions = [[25, 60]]
(a*n+b) | 2^n - 32  with a=8, b=22 : n solutions = [[5, 35, 61]]
(a*n+b) | 2^n - 42  with a=8, b=22 : n solutions = [[2, 9]]
(a*n+b) | 2^n - -39  with a=8, b=23 : n solutions = [[3, 4]]
(a*n+b) | 2^n - 4  with a=8, b=23 : n solutions = [[2, 32, 38]]
(a*n+b) | 2^n - 16  with a=8, b=23 : n solutions = [[4, 56]]
(a*n+b) | 2^n - 32  with a=8, b=23 : n solutions = [[5, 29, 41]]
(a*n+b) | 2^n - 49  with a=8, b=23 : n solutions = [[7, 14]]
(a*n+b) | 2^n - 50  with a=8, b=23 : n solutions = [[11, 12]]
(a*n+b) | 2^n - 55  with a=8, b=23 : n solutions = [[3, 28, 62]]
(a*n+b) | 2^n - -40  with a=8, b=24 : n solutions = [[3, 4, 20]]
(a*n+b) | 2^n - -32  with a=8, b=24 : n solutions = [[5, 7, 23, 30, 40, 65]]
(a*n+b) | 2^n - -16  with a=8, b=24 : n solutions = [[10, 19]]
(a*n+b) | 2^n - -8  with a=8, b=24 : n solutions = [[6, 8]]
(a*n+b) | 2^n - 8  with a=8, b=24 : n solutions = [[3, 28]]
(a*n+b) | 2^n - 16  with a=8, b=24 : n solutions = [[4, 12, 46, 59]]
(a*n+b) | 2^n - 32  with a=8, b=24 : n solutions = [[5, 9, 11, 17, 57]]
(a*n+b) | 2^n - 40  with a=8, b=24 : n solutions = [[36, 50]]
(a*n+b) | 2^n - 48  with a=8, b=24 : n solutions = [[7, 35]]
(a*n+b) | 2^n - -41  with a=8, b=25 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -32  with a=8, b=25 : n solutions = [[29, 35]]
(a*n+b) | 2^n - -4  with a=8, b=25 : n solutions = [[20, 44]]
(a*n+b) | 2^n - 8  with a=8, b=25 : n solutions = [[3, 27]]
(a*n+b) | 2^n - 14  with a=8, b=25 : n solutions = [[11, 19, 21]]
(a*n+b) | 2^n - -52  with a=8, b=26 : n solutions = [[12, 23]]
(a*n+b) | 2^n - -42  with a=8, b=26 : n solutions = [[3, 4, 54]]
(a*n+b) | 2^n - -38  with a=8, b=26 : n solutions = [[2, 14]]
(a*n+b) | 2^n - -36  with a=8, b=26 : n solutions = [[7, 10]]
(a*n+b) | 2^n - -14  with a=8, b=26 : n solutions = [[8, 25]]
(a*n+b) | 2^n - 2  with a=8, b=26 : n solutions = [[13, 29]]
(a*n+b) | 2^n - 4  with a=8, b=26 : n solutions = [[2, 18, 26]]
(a*n+b) | 2^n - 16  with a=8, b=26 : n solutions = [[4, 37, 52]]
(a*n+b) | 2^n - 32  with a=8, b=26 : n solutions = [[5, 33, 65]]
(a*n+b) | 2^n - 46  with a=8, b=26 : n solutions = [[2, 7]]
(a*n+b) | 2^n - -43  with a=8, b=27 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -38  with a=8, b=27 : n solutions = [[7, 44]]
(a*n+b) | 2^n - -36  with a=8, b=27 : n solutions = [[35, 37]]
(a*n+b) | 2^n - -11  with a=8, b=27 : n solutions = [[6, 30]]
(a*n+b) | 2^n - 1  with a=8, b=27 : n solutions = [[18, 36]]
(a*n+b) | 2^n - 8  with a=8, b=27 : n solutions = [[3, 45]]
(a*n+b) | 2^n - 37  with a=8, b=27 : n solutions = [[12, 42]]
(a*n+b) | 2^n - -56  with a=8, b=28 : n solutions = [[10, 71]]
(a*n+b) | 2^n - -52  with a=8, b=28 : n solutions = [[19, 37, 38]]
(a*n+b) | 2^n - -44  with a=8, b=28 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -40  with a=8, b=28 : n solutions = [[2, 7, 11, 31]]
(a*n+b) | 2^n - -20  with a=8, b=28 : n solutions = [[8, 23, 63]]
(a*n+b) | 2^n - -12  with a=8, b=28 : n solutions = [[6, 45, 59]]
(a*n+b) | 2^n - 4  with a=8, b=28 : n solutions = [[2, 12, 14]]
(a*n+b) | 2^n - 8  with a=8, b=28 : n solutions = [[3, 13, 43]]
(a*n+b) | 2^n - 16  with a=8, b=28 : n solutions = [[4, 16, 18, 24, 28, 60]]
(a*n+b) | 2^n - 32  with a=8, b=28 : n solutions = [[5, 29, 35, 61]]
(a*n+b) | 2^n - 52  with a=8, b=28 : n solutions = [[10, 66]]
(a*n+b) | 2^n - 60  with a=8, b=28 : n solutions = [[3, 15]]
(a*n+b) | 2^n - -45  with a=8, b=29 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -29  with a=8, b=29 : n solutions = [[12, 72]]
(a*n+b) | 2^n - 4  with a=8, b=29 : n solutions = [[2, 20, 22, 38, 44, 46, 58, 62]]
(a*n+b) | 2^n - 8  with a=8, b=29 : n solutions = [[3, 63, 75]]
(a*n+b) | 2^n - 32  with a=8, b=29 : n solutions = [[5, 65]]
(a*n+b) | 2^n - 43  with a=8, b=29 : n solutions = [[7, 10]]
(a*n+b) | 2^n - 49  with a=8, b=29 : n solutions = [[2, 18]]
(a*n+b) | 2^n - -54  with a=8, b=30 : n solutions = [[19, 61]]
(a*n+b) | 2^n - -46  with a=8, b=30 : n solutions = [[3, 4]]
(a*n+b) | 2^n - -38  with a=8, b=30 : n solutions = [[5, 25]]
(a*n+b) | 2^n - -34  with a=8, b=30 : n solutions = [[16, 20]]
(a*n+b) | 2^n - 4  with a=8, b=30 : n solutions = [[2, 26]]
(a*n+b) | 2^n - 8  with a=8, b=30 : n solutions = [[3, 39, 43, 75]]
(a*n+b) | 2^n - 10  with a=8, b=30 : n solutions = [[24, 59]]
(a*n+b) | 2^n - 16  with a=8, b=30 : n solutions = [[4, 34, 60]]
(a*n+b) | 2^n - 32  with a=8, b=30 : n solutions = [[5, 65, 77]]
(a*n+b) | 2^n - 42  with a=8, b=30 : n solutions = [[7, 11]]

[showing lines 6415-7201 of 7201; full output saved to C:\Users\davea\.local\share\opencode\shell\42e98eab183787e1641ac0843d92011618d78c46\sh_24b42c45d001iA1IQZs7PECn6f.out]
> build · flint-40b-free


[ERROR/TIMEOUT after 180.0s]: Command '['opencode', 'run', '--auto', '-m', 'opencode/flint-40b-free', 'CRITICAL DEFINITION — Erdős Problem 479:\nFor integer k != 1, define A(k) = { n in Z_{>0} : n | 2^n - k }.\nLet omega_o(n) = #{ p : p odd prime, p | n }, and A_{<=r}(k) = { n in A(k) : omega_o(n) <= r }.\nAlready PROVED & FORMALIZED in ProofGen/Erdos479/*.lean (do NOT modify any repository files!):\n- A(k) is infinite for k in {0, -1} union {2^i : i >= 1} union {-2^i : i >= 1}.\n- For all k != 1, exists n > 1 in A(k) (k=3 witness: 4700063497 = 19 * 47 * 5263229).\n- If n in A(k): k odd => n odd; 2^a | n => 2^a | k; odd p | k => p !| n.\n- Global Euler valuation bound: odd prime p, p^a | n in A(k) => p^a | k^(p-1) - 1.\n- Hence for k not in {-1, 0, 1}, any finite prime set S supports finitely many n in A(k).\n- For k not in {2^i : i >= 0}, any fixed M >= 1 admits finitely many primes p with M*p in A(k).\n- Prime-adjoining lemma: n in A(k), p prime, p !| n, p | 2^n - k, k^p == k (mod n) => n*p in A(k).\nRULES: Do NOT edit repo files. Do NOT waste turns browsing huge docs; all needed definitions are above. Use fast inline Python (`python -c ...`) ONLY to test edge cases or verify claims. Be brutally honest: clearly separate PROVED, CONJECTURED, REFUTED, and OPEN/OBSTRUCTED.\n\nROLE: Agent 4 — Recursive Invariant & Generalizing Special Cases Researcher (Track C).\nCompare the mechanisms of k=0 (2^m), k=2 (odd p / 2^n-1), k=-1 (3^m), k=-2 (coupled n-1 | 2^n+1), k=2^i (n=ip + primes == 1 mod d), and k=-2^i (Bang lift n -> np via Phi_{2(n-i)}(2)).\n1. Systematically test whether ANY new family of integers k (such as k = 1 - 2^i, k = 2^i + 1, k = 2^a +- 2^b, k = c * 2^i for odd |c| >= 3, or parametric coupled invariants (a*n + b) | 2^n - d) yields an unconditional proof.\n2. Explain structurally WHY 2^n - k splitting as a power-scaled binomial 2^a (2^{n-a} +- 1) is needed by all 5 known proofs, and identify any potential generalized coupled recurrences or obstructions (check in Python up to 10^5).']' timed out after 180 seconds
