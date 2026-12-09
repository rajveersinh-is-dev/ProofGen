# Phase 47 — S1 Direct Seed Search Data (Erdős Problem 479)

Direct scan for elements of `A(k) = {n ≥ 1 : n ∣ 2^n − k}` via the exact test `pow(2, n, n) == k % n` (Python `%`, correct for negative `k`), over **every** `n` in `[2, NMAX]` (no skipping except `n < 2`; odd `n` included for even `k`, even `n` included for odd `k`) with `multiprocessing.Pool` over `k`. This catches all shapes (prime powers, semiprimes/`2pq`, 3+ prime factors, odd `n`, …), unlike the structured `2pq` prime-hit routes of previous censuses.

- Date (UTC start): `2026-12-09T03:08:27.232667+00:00`
- Budget: 480s search; actual search wall: 478.2s; CPUs: 12
- Calibration (first 200,000 `n`, `k=12`): 0.2008s, 995,811.7/s/core (6 hits in range, discarded — baseline stage rescans from `n=2`). Initial aggregate estimate 6,572,357.0/s (×0.55 derating for larger `n`).
- Factorization: trial division by all 78,498 primes ≤ 1,000,000; every hit independently re-verified (`pow(2,n,n) == k % n`); reverification mismatches: 0.
- k values: 82 targets (47 even, 35 odd) + 5 validation [36, 18, 10, 6, -3].
- NEW marking (task definition): hit not in the known list for validation `k` (known map: 36:[1738, 21338], -3:[5, 917, 3223, 62911, 326329, 395819], 6:[10669, 6611474], 18:[86555]); every hit for a target `k` is NEW. For validation `k=10` no known list was supplied, so all its hits count as NEW under this rule.
- Size tiers are also reported (`n≤200000`, `200001..3000000`, `n>3000000`) because small hits (e.g. `n=2` for even `k`) are trivial; the headline verdict below uses the large tier `n>3,000,000`.

## Timing / stages

| stage | planned NMAX | status | k tasks | iterations | wall (s) | measured rate (n/s) | hits in stage |
|---|---|---|---|---|---|---|---|
| baseline_3M_all | 3,000,000 | completed | 87 | 260,999,913 | 67.946 | 3841299.0 | 647 |
| all_10M | 10,000,000 | completed | 87 | 609,000,000 | 135.515 | 4493970.0 | 57 |
| all_20M | 20,000,000 | completed | 87 | 870,000,000 | 234.089 | 3716528.4 | 39 |
| top_priority_50M | 50,000,000 | shrunk_final | 32 | 143,559,136 | 40.136 | 3576777.6 | 3 |

## Validation check (known hits must appear)

| k | NMAX reached | known | found | missing | all found |
|---|---|---|---|---|---|
| 36 | 20,000,000 | [1738, 21338] | [1738, 21338] | []  | True |
| 18 | 20,000,000 | [86555] | [86555] | []  | True |
| 10 | 20,000,000 | [] | [] | []  | True |
| 6 | 20,000,000 | [10669, 6611474] | [10669, 6611474] | []  | True |
| -3 | 20,000,000 | [5, 917, 3223, 62911, 326329, 395819] | [5, 917, 3223, 62911, 326329, 395819] | []  | True |

Note: `k=18, n=86555` (coherent-pool seed) presence is checked above. `k=6, n=6611474` is only findable if NMAX for k=6 exceeds it.

## Per-k summary

| k | category | prio | NMAX reached | total hits | NEW (task def.) | NEW >200k | NEW >3M | largest hit |
|---|---|---|---|---|---|---|---|---|
| 36 | validation | — | 20,000,000 | 13 | 11 | 4 | 2 | 13222948 |
| 18 | validation | — | 20,000,000 | 24 | 23 | 9 | 5 | 19617187 |
| 10 | validation | — | 20,000,000 | 5 | 5 | 1 | 0 | 262134 |
| 6 | validation | — | 20,000,000 | 3 | 1 | 0 | 0 | 6611474 |
| -3 | validation | — | 20,000,000 | 6 | 0 | 0 | 0 | 395819 |
| 12 | target_even | 1 | 24,486,223 | 9 | 9 | 3 | 1 | 4031785 |
| 14 | target_even | 2 | 24,486,223 | 11 | 11 | 6 | 4 | 24372562 |
| 20 | target_even | 3 | 24,486,223 | 4 | 4 | 0 | 0 | 2951 |
| 22 | target_even | 4 | 24,486,223 | 6 | 6 | 1 | 0 | 1048434 |
| 24 | target_even | 5 | 24,486,223 | 8 | 8 | 0 | 0 | 81028 |
| 26 | target_even | 6 | 24,486,223 | 10 | 10 | 2 | 0 | 364634 |
| 28 | target_even | 7 | 24,486,223 | 18 | 18 | 3 | 3 | 4689061 |
| 30 | target_even | 8 | 24,486,223 | 13 | 13 | 5 | 4 | 14561758 |
| 34 | target_even | 9 | 24,486,223 | 20 | 20 | 8 | 7 | 19731394 |
| 38 | target_even | 10 | 24,486,223 | 8 | 8 | 1 | 1 | 7098418 |
| 40 | target_even | 11 | 24,486,223 | 16 | 16 | 5 | 4 | 18537061 |
| 44 | target_even | 12 | 24,486,223 | 18 | 18 | 4 | 2 | 4731757 |
| 46 | target_even | 13 | 24,486,223 | 13 | 13 | 6 | 1 | 15775487 |
| 50 | target_even | 14 | 24,486,223 | 20 | 20 | 10 | 7 | 17630529 |
| 52 | target_even | 15 | 24,486,223 | 11 | 11 | 3 | 2 | 8119513 |
| 54 | target_even | 16 | 24,486,223 | 11 | 11 | 4 | 3 | 11486074 |
| 56 | target_even | 17 | 24,486,223 | 15 | 15 | 3 | 0 | 1478840 |
| 58 | target_even | 18 | 24,486,223 | 8 | 8 | 3 | 2 | 18656197 |
| 60 | target_even | 19 | 24,486,223 | 12 | 12 | 1 | 0 | 480452 |
| 62 | target_even | 20 | 24,486,223 | 15 | 15 | 3 | 3 | 11748297 |
| 66 | target_even | 21 | 24,486,223 | 7 | 7 | 3 | 1 | 11832917 |
| 68 | target_even | 22 | 24,486,223 | 20 | 20 | 5 | 3 | 22505775 |
| 70 | target_even | 23 | 24,486,223 | 6 | 6 | 2 | 1 | 17993382 |
| 74 | target_even | 24 | 24,486,223 | 14 | 14 | 3 | 0 | 1332590 |
| 78 | target_even | 25 | 20,000,000 | 5 | 5 | 0 | 0 | 70682 |
| 82 | target_even | 26 | 20,000,000 | 19 | 19 | 4 | 2 | 15378814 |
| 86 | target_even | 27 | 20,000,000 | 12 | 12 | 3 | 3 | 17989977 |
| 90 | target_even | 28 | 20,000,000 | 7 | 7 | 1 | 0 | 429602 |
| 94 | target_even | 29 | 20,000,000 | 9 | 9 | 2 | 1 | 8973478 |
| 98 | target_even | 30 | 20,000,000 | 18 | 18 | 3 | 2 | 19776819 |
| -6 | target_even | 31 | 20,000,000 | 3 | 3 | 0 | 0 | 1030 |
| -10 | target_even | 32 | 20,000,000 | 9 | 9 | 0 | 0 | 16394 |
| -14 | target_even | 33 | 20,000,000 | 4 | 4 | 1 | 1 | 6635771 |
| -18 | target_even | 34 | 20,000,000 | 7 | 7 | 0 | 0 | 7925 |
| -22 | target_even | 35 | 20,000,000 | 10 | 10 | 1 | 0 | 860953 |
| -26 | target_even | 36 | 20,000,000 | 32 | 32 | 8 | 4 | 18365850 |
| -30 | target_even | 37 | 20,000,000 | 6 | 6 | 0 | 0 | 46138 |
| -34 | target_even | 38 | 20,000,000 | 8 | 8 | 0 | 0 | 5421 |
| -38 | target_even | 39 | 20,000,000 | 15 | 15 | 3 | 3 | 13732019 |
| -42 | target_even | 40 | 20,000,000 | 10 | 10 | 2 | 1 | 14301898 |
| -46 | target_even | 41 | 20,000,000 | 13 | 13 | 3 | 1 | 12661126 |
| -50 | target_even | 42 | 20,000,000 | 7 | 7 | 2 | 2 | 15112038 |
| -54 | target_even | 43 | 20,000,000 | 20 | 20 | 7 | 4 | 10012639 |
| -58 | target_even | 44 | 20,000,000 | 8 | 8 | 0 | 0 | 82065 |
| -62 | target_even | 45 | 20,000,000 | 18 | 18 | 5 | 1 | 9466182 |
| -66 | target_even | 46 | 20,000,000 | 7 | 7 | 1 | 0 | 2727089 |
| -70 | target_even | 47 | 20,000,000 | 6 | 6 | 1 | 0 | 489646 |
| 3 | target_odd | 48 | 24,486,223 | 0 | 0 | 0 | 0 | None |
| 5 | target_odd | 49 | 24,486,223 | 2 | 2 | 0 | 0 | 19147 |
| 7 | target_odd | 50 | 24,486,223 | 4 | 4 | 1 | 1 | 3830879 |
| 9 | target_odd | 51 | 24,486,223 | 3 | 3 | 2 | 1 | 16888457 |
| 11 | target_odd | 52 | 24,486,223 | 2 | 2 | 1 | 0 | 262279 |
| 13 | target_odd | 53 | 24,486,223 | 3 | 3 | 1 | 1 | 4834519 |
| 15 | target_odd | 54 | 24,486,223 | 3 | 3 | 0 | 0 | 44669 |
| 17 | target_odd | 55 | 24,486,223 | 8 | 8 | 2 | 0 | 2027985 |
| 19 | target_odd | 56 | 20,000,000 | 4 | 4 | 1 | 1 | 3345113 |
| 21 | target_odd | 57 | 20,000,000 | 2 | 2 | 1 | 1 | 3175999 |
| 23 | target_odd | 58 | 20,000,000 | 5 | 5 | 0 | 0 | 80481 |
| 25 | target_odd | 59 | 20,000,000 | 2 | 2 | 0 | 0 | 95921 |
| 29 | target_odd | 60 | 20,000,000 | 8 | 8 | 4 | 1 | 4657821 |
| 31 | target_odd | 61 | 20,000,000 | 2 | 2 | 0 | 0 | 140039 |
| 33 | target_odd | 62 | 20,000,000 | 1 | 1 | 0 | 0 | 31 |
| 35 | target_odd | 63 | 20,000,000 | 11 | 11 | 4 | 1 | 3261731 |
| 37 | target_odd | 64 | 20,000,000 | 4 | 4 | 1 | 1 | 14364571 |
| 39 | target_odd | 65 | 20,000,000 | 4 | 4 | 1 | 1 | 8176423 |
| 41 | target_odd | 66 | 20,000,000 | 6 | 6 | 1 | 0 | 584349 |
| 43 | target_odd | 67 | 20,000,000 | 5 | 5 | 0 | 0 | 7871 |
| 45 | target_odd | 68 | 20,000,000 | 2 | 2 | 1 | 0 | 345119 |
| 47 | target_odd | 69 | 20,000,000 | 6 | 6 | 0 | 0 | 143321 |
| 49 | target_odd | 70 | 20,000,000 | 3 | 3 | 1 | 0 | 1075439 |
| -5 | target_odd | 71 | 20,000,000 | 8 | 8 | 4 | 2 | 10289371 |
| -7 | target_odd | 72 | 20,000,000 | 4 | 4 | 1 | 1 | 6308237 |
| -9 | target_odd | 73 | 20,000,000 | 5 | 5 | 1 | 0 | 432091 |
| -11 | target_odd | 74 | 20,000,000 | 1 | 1 | 0 | 0 | 13 |
| -13 | target_odd | 75 | 20,000,000 | 6 | 6 | 1 | 0 | 419433 |
| -15 | target_odd | 76 | 20,000,000 | 5 | 5 | 3 | 1 | 17463667 |
| -17 | target_odd | 77 | 20,000,000 | 4 | 4 | 0 | 0 | 12017 |
| -19 | target_odd | 78 | 20,000,000 | 15 | 15 | 3 | 2 | 13929181 |
| -21 | target_odd | 79 | 20,000,000 | 1 | 1 | 0 | 0 | 23 |
| -25 | target_odd | 80 | 20,000,000 | 3 | 3 | 1 | 1 | 3330723 |
| -27 | target_odd | 81 | 20,000,000 | 5 | 5 | 2 | 1 | 5942189 |
| -29 | target_odd | 82 | 20,000,000 | 2 | 2 | 1 | 0 | 1502261 |

Totals: hits 746; NEW (task definition) 735; NEW with n>200,000: 184; NEW large (n>3,000,000): 98 across k = [-62, -54, -50, -46, -42, -38, -27, -26, -25, -19, -15, -14, -7, -5, 7, 9, 12, 13, 14, 18, 19, 21, 28, 29, 30, 34, 35, 36, 37, 38, 39, 40, 44, 46, 50, 52, 54, 58, 62, 66, 68, 70, 82, 86, 94, 98].

## NEW large hits (n > 3,000,000) with factorization

| k | n | factorization | shape |
|---|---|---|---|
| 36 | 9142057 | 41*222977 | semiprime |
| 36 | 13222948 | 2^2*211*15667 | multiprime |
| 18 | 4260059 | 149*28591 | semiprime |
| 18 | 6469715 | 5*7^2*26407 | multiprime |
| 18 | 10538675 | 5^2*7^3*1229 | multiprime |
| 18 | 15374219 | 7*439*5003 | multiprime |
| 18 | 19617187 | 499*39313 | semiprime |
| 12 | 4031785 | 5*23*35059 | multiprime |
| 14 | 3820821 | 3*193*6599 | multiprime |
| 14 | 9227438 | 2*11*419429 | multiprime |
| 14 | 21728810 | 2*5*61*179*199 | multiprime |
| 14 | 24372562 | 2*223*54647 | multiprime |
| 28 | 3494412 | 2^2*3^2*113*859 | multiprime |
| 28 | 4473836 | 2^2*47*53*449 | multiprime |
| 28 | 4689061 | 13*107*3371 | multiprime |
| 30 | 6588043 | 7*11*67*1277 | multiprime |
| 30 | 7930534 | 2*17*233251 | multiprime |
| 30 | 12971534 | 2*37*175291 | multiprime |
| 30 | 14561758 | 2*17*359*1193 | multiprime |
| 34 | 4743530 | 2*5*11*29*1487 | multiprime |
| 34 | 4980413 | 19*262127 | semiprime |
| 34 | 9155410 | 2*5*11*83231 | multiprime |
| 34 | 9767670 | 2*3*5*11*29599 | multiprime |
| 34 | 18652278 | 2*3*29*107197 | multiprime |
| 34 | 19288886 | 2*29*332567 | multiprime |
| 34 | 19731394 | 2*383*25759 | multiprime |
| 38 | 7098418 | 2*17^2*12281 | multiprime |
| 40 | 3319212 | 2^2*3*13*21277 | multiprime |
| 40 | 4754856 | 2^3*3*67*2957 | multiprime |
| 40 | 8719464 | 2^3*3*13*27947 | multiprime |
| 40 | 18537061 | 29*179*3571 | multiprime |
| 44 | 4667908 | 2^2*7*43*3877 | multiprime |
| 44 | 4731757 | 97*48781 | semiprime |
| 46 | 15775487 | 7*13*173357 | multiprime |
| 50 | 3233171 | 37*87383 | semiprime |
| 50 | 3630849 | 3*23*101*521 | multiprime |
| 50 | 5858261 | 23*29*8783 | multiprime |
| 50 | 16297953 | 3*7*19*40847 | multiprime |
| 50 | 17009517 | 3*7^2*251*461 | multiprime |
| 50 | 17206359 | 3*1031*5563 | multiprime |
| 50 | 17630529 | 3*7*269*3121 | multiprime |
| 52 | 7863277 | 37*461^2 | multiprime |
| 52 | 8119513 | 2293*3541 | semiprime |
| 54 | 3531133 | 179*19727 | semiprime |
| 54 | 3871642 | 2*601*3221 | multiprime |
| 54 | 11486074 | 2*43*133559 | multiprime |
| 58 | 3858733 | 23*167771 | semiprime |
| 58 | 18656197 | 7*23*115877 | multiprime |
| 62 | 4643722 | 2*37*62753 | multiprime |
| 62 | 6403765 | 5*571*2243 | multiprime |
| 62 | 11748297 | 3*11*577*617 | multiprime |
| 66 | 11832917 | 31*381707 | semiprime |
| 68 | 4902711 | 3*11*29*47*109 | multiprime |
| 68 | 17706075 | 3*5^2*47*5023 | multiprime |
| 68 | 22505775 | 3*5^2*109*2753 | multiprime |
| 70 | 17993382 | 2*3*11*227*1201 | multiprime |
| 82 | 11124378 | 2*3^4*68669 | multiprime |
| 82 | 15378814 | 2*11*699037 | multiprime |
| 86 | 5890089 | 3*71*27653 | multiprime |
| 86 | 14821582 | 2*41*180751 | multiprime |
| 86 | 17989977 | 3*227*26417 | multiprime |
| 94 | 8973478 | 2*757*5927 | multiprime |
| 98 | 7268495 | 5*13*67*1669 | multiprime |
| 98 | 19776819 | 3*157*199*211 | multiprime |
| -14 | 6635771 | 449*14779 | semiprime |
| -26 | 3040794 | 2*3^3*56311 | multiprime |
| -26 | 5595510 | 2*3*5*37*71^2 | multiprime |
| -26 | 11241430 | 2*5*71^2*223 | multiprime |
| -26 | 18365850 | 2*3^2*5^2*40813 | multiprime |
| -38 | 5414743 | 647*8369 | semiprime |
| -38 | 8308614 | 2*3*17*81457 | multiprime |
| -38 | 13732019 | 7*263*7459 | multiprime |
| -42 | 14301898 | 2*13*550073 | multiprime |
| -46 | 12661126 | 2*149*42487 | multiprime |
| -50 | 9872034 | 2*3*107*15377 | multiprime |
| -50 | 15112038 | 2*3*107*23539 | multiprime |
| -54 | 3752623 | 7*229*2341 | multiprime |
| -54 | 4986601 | 37*307*439 | multiprime |
| -54 | 9490138 | 2*7*701*967 | multiprime |
| -54 | 10012639 | 7*13*19*5791 | multiprime |
| -62 | 9466182 | 2*3^2*11*47809 | multiprime |
| 7 | 3830879 | 13*103*2861 | multiprime |
| 9 | 16888457 | 239*70663 | semiprime |
| 13 | 4834519 | 59*67*1223 | multiprime |
| 19 | 3345113 | 593*5641 | semiprime |
| 21 | 3175999 | 1069*2971 | semiprime |
| 29 | 4657821 | 3*7*293*757 | multiprime |
| 35 | 3261731 | 11*61*4861 | multiprime |
| 37 | 14364571 | 13*179*6173 | multiprime |
| 39 | 8176423 | 797*10259 | semiprime |
| -5 | 3627557 | 41*103*859 | multiprime |
| -5 | 10289371 | 167*61613 | semiprime |
| -7 | 6308237 | 13*139*3491 | multiprime |
| -15 | 17463667 | 13*37*36307 | multiprime |
| -19 | 12151489 | 7*137*12671 | multiprime |
| -19 | 13929181 | 7^2*284269 | multiprime |
| -25 | 3330723 | 3*11*100931 | multiprime |
| -27 | 5942189 | 11^2*49109 | multiprime |

## Verdict

[NEW SEEDS FOUND: (k=36, n=9142057, 41*222977), (k=36, n=13222948, 2^2*211*15667), (k=18, n=4260059, 149*28591), (k=18, n=6469715, 5*7^2*26407), (k=18, n=10538675, 5^2*7^3*1229), (k=18, n=15374219, 7*439*5003), (k=18, n=19617187, 499*39313), (k=12, n=4031785, 5*23*35059), (k=14, n=3820821, 3*193*6599), (k=14, n=9227438, 2*11*419429), (k=14, n=21728810, 2*5*61*179*199), (k=14, n=24372562, 2*223*54647), (k=28, n=3494412, 2^2*3^2*113*859), (k=28, n=4473836, 2^2*47*53*449), (k=28, n=4689061, 13*107*3371), (k=30, n=6588043, 7*11*67*1277), (k=30, n=7930534, 2*17*233251), (k=30, n=12971534, 2*37*175291), (k=30, n=14561758, 2*17*359*1193), (k=34, n=4743530, 2*5*11*29*1487), (k=34, n=4980413, 19*262127), (k=34, n=9155410, 2*5*11*83231), (k=34, n=9767670, 2*3*5*11*29599), (k=34, n=18652278, 2*3*29*107197), (k=34, n=19288886, 2*29*332567), (k=34, n=19731394, 2*383*25759), (k=38, n=7098418, 2*17^2*12281), (k=40, n=3319212, 2^2*3*13*21277), (k=40, n=4754856, 2^3*3*67*2957), (k=40, n=8719464, 2^3*3*13*27947), (k=40, n=18537061, 29*179*3571), (k=44, n=4667908, 2^2*7*43*3877), (k=44, n=4731757, 97*48781), (k=46, n=15775487, 7*13*173357), (k=50, n=3233171, 37*87383), (k=50, n=3630849, 3*23*101*521), (k=50, n=5858261, 23*29*8783), (k=50, n=16297953, 3*7*19*40847), (k=50, n=17009517, 3*7^2*251*461), (k=50, n=17206359, 3*1031*5563), (k=50, n=17630529, 3*7*269*3121), (k=52, n=7863277, 37*461^2), (k=52, n=8119513, 2293*3541), (k=54, n=3531133, 179*19727), (k=54, n=3871642, 2*601*3221), (k=54, n=11486074, 2*43*133559), (k=58, n=3858733, 23*167771), (k=58, n=18656197, 7*23*115877), (k=62, n=4643722, 2*37*62753), (k=62, n=6403765, 5*571*2243), (k=62, n=11748297, 3*11*577*617), (k=66, n=11832917, 31*381707), (k=68, n=4902711, 3*11*29*47*109), (k=68, n=17706075, 3*5^2*47*5023), (k=68, n=22505775, 3*5^2*109*2753), (k=70, n=17993382, 2*3*11*227*1201), (k=82, n=11124378, 2*3^4*68669), (k=82, n=15378814, 2*11*699037), (k=86, n=5890089, 3*71*27653), (k=86, n=14821582, 2*41*180751), (k=86, n=17989977, 3*227*26417), (k=94, n=8973478, 2*757*5927), (k=98, n=7268495, 5*13*67*1669), (k=98, n=19776819, 3*157*199*211), (k=-14, n=6635771, 449*14779), (k=-26, n=3040794, 2*3^3*56311), (k=-26, n=5595510, 2*3*5*37*71^2), (k=-26, n=11241430, 2*5*71^2*223), (k=-26, n=18365850, 2*3^2*5^2*40813), (k=-38, n=5414743, 647*8369), (k=-38, n=8308614, 2*3*17*81457), (k=-38, n=13732019, 7*263*7459), (k=-42, n=14301898, 2*13*550073), (k=-46, n=12661126, 2*149*42487), (k=-50, n=9872034, 2*3*107*15377), (k=-50, n=15112038, 2*3*107*23539), (k=-54, n=3752623, 7*229*2341), (k=-54, n=4986601, 37*307*439), (k=-54, n=9490138, 2*7*701*967), (k=-54, n=10012639, 7*13*19*5791), (k=-62, n=9466182, 2*3^2*11*47809), (k=7, n=3830879, 13*103*2861), (k=9, n=16888457, 239*70663), (k=13, n=4834519, 59*67*1223), (k=19, n=3345113, 593*5641), (k=21, n=3175999, 1069*2971), (k=29, n=4657821, 3*7*293*757), (k=35, n=3261731, 11*61*4861), (k=37, n=14364571, 13*179*6173), (k=39, n=8176423, 797*10259), (k=-5, n=3627557, 41*103*859), (k=-5, n=10289371, 167*61613), (k=-7, n=6308237, 13*139*3491), (k=-15, n=17463667, 13*37*36307), (k=-19, n=12151489, 7*137*12671), (k=-19, n=13929181, 7^2*284269), (k=-25, n=3330723, 3*11*100931), (k=-27, n=5942189, 11^2*49109)]

Criterion: NEW (task definition) with `n > 3,000,000`. NEW hits with `200,000 < n ≤ 3,000,000` and all small hits are listed in the appendix below and in the JSON.

## Appendix — all hits by k (n : factorization [NEW] [tier])

### k = 36 (validation, NMAX=20,000,000, hits=13)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 17=17 [NEW n<=200000; prime]; 20=2^2*5 [NEW n<=200000; multiprime]; 697=17*41 [NEW n<=200000; semiprime]; 1738=2*11*79 [n<=200000; multiprime]; 2060=2^2*5*103 [NEW n<=200000; multiprime]; 10180=2^2*5*509 [NEW n<=200000; multiprime]; 21338=2*47*227 [n<=200000; multiprime]; 500089=17*23*1279 [NEW 200001..3000000; multiprime]; 552838=2*11*13*1933 [NEW 200001..3000000; multiprime]; 9142057=41*222977 [NEW n>3000000; semiprime]; 13222948=2^2*211*15667 [NEW n>3000000; multiprime]

### k = 18 (validation, NMAX=20,000,000, hits=24)

2=2 [NEW n<=200000; prime]; 14=2*7 [NEW n<=200000; semiprime]; 35=5*7 [NEW n<=200000; semiprime]; 77=7*11 [NEW n<=200000; semiprime]; 98=2*7^2 [NEW n<=200000; multiprime]; 686=2*7^3 [NEW n<=200000; multiprime]; 1715=5*7^3 [NEW n<=200000; multiprime]; 5957=7*23*37 [NEW n<=200000; multiprime]; 18995=5*29*131 [NEW n<=200000; multiprime]; 26075=5^2*7*149 [NEW n<=200000; multiprime]; 43921=167*263 [NEW n<=200000; semiprime]; 49901=139*359 [NEW n<=200000; semiprime]; 52334=2*137*191 [NEW n<=200000; multiprime]; 86555=5*7*2473 [n<=200000; multiprime]; 102475=5^2*4099 [NEW n<=200000; multiprime]; 221995=5*29*1531 [NEW 200001..3000000; multiprime]; 250355=5*7*23*311 [NEW 200001..3000000; multiprime]; 1228283=7^3*3581 [NEW 200001..3000000; multiprime]; 1493597=7*23*9277 [NEW 200001..3000000; multiprime]; 4260059=149*28591 [NEW n>3000000; semiprime]; 6469715=5*7^2*26407 [NEW n>3000000; multiprime]; 10538675=5^2*7^3*1229 [NEW n>3000000; multiprime]; 15374219=7*439*5003 [NEW n>3000000; multiprime]; 19617187=499*39313 [NEW n>3000000; semiprime]

### k = 10 (validation, NMAX=20,000,000, hits=5)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 18=2*3^2 [NEW n<=200000; multiprime]; 16666=2*13*641 [NEW n<=200000; multiprime]; 262134=2*3^2*14563 [NEW 200001..3000000; multiprime]

### k = 6 (validation, NMAX=20,000,000, hits=3)

2=2 [NEW n<=200000; prime]; 10669=47*227 [n<=200000; semiprime]; 6611474=2*211*15667 [n>3000000; multiprime]

### k = -3 (validation, NMAX=20,000,000, hits=6)

5=5 [n<=200000; prime]; 917=7*131 [n<=200000; semiprime]; 3223=11*293 [n<=200000; semiprime]; 62911=53*1187 [n<=200000; semiprime]; 326329=59*5531 [200001..3000000; semiprime]; 395819=101*3919 [200001..3000000; semiprime]

### k = 12 (target_even, NMAX=24,486,223, hits=9)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 5=5 [NEW n<=200000; prime]; 3763=53*71 [NEW n<=200000; semiprime]; 125714=2*239*263 [NEW n<=200000; multiprime]; 167716=2^2*23*1823 [NEW n<=200000; multiprime]; 1803962=2*179*5039 [NEW 200001..3000000; multiprime]; 2895548=2^2*61*11867 [NEW 200001..3000000; multiprime]; 4031785=5*23*35059 [NEW n>3000000; multiprime]

### k = 14 (target_even, NMAX=24,486,223, hits=11)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 10=2*5 [NEW n<=200000; semiprime]; 1010=2*5*101 [NEW n<=200000; multiprime]; 61610=2*5*61*101 [NEW n<=200000; multiprime]; 469730=2*5*107*439 [NEW 200001..3000000; multiprime]; 2037190=2*5*137*1487 [NEW 200001..3000000; multiprime]; 3820821=3*193*6599 [NEW n>3000000; multiprime]; 9227438=2*11*419429 [NEW n>3000000; multiprime]; 21728810=2*5*61*179*199 [NEW n>3000000; multiprime]; 24372562=2*223*54647 [NEW n>3000000; multiprime]

### k = 20 (target_even, NMAX=24,486,223, hits=4)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 2951=13*227 [NEW n<=200000; semiprime]

### k = 22 (target_even, NMAX=24,486,223, hits=6)

2=2 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 42=2*3*7 [NEW n<=200000; multiprime]; 13746=2*3*29*79 [NEW n<=200000; multiprime]; 1048434=2*3*197*887 [NEW 200001..3000000; multiprime]

### k = 24 (target_even, NMAX=24,486,223, hits=8)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 8=2^3 [NEW n<=200000; prime_power]; 10=2*5 [NEW n<=200000; semiprime]; 11=11 [NEW n<=200000; prime]; 50=2*5^2 [NEW n<=200000; multiprime]; 232=2^3*29 [NEW n<=200000; multiprime]; 81028=2^2*47*431 [NEW n<=200000; multiprime]

### k = 26 (target_even, NMAX=24,486,223, hits=10)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 22=2*11 [NEW n<=200000; semiprime]; 27=3^3 [NEW n<=200000; prime_power]; 2714=2*23*59 [NEW n<=200000; multiprime]; 17861=53*337 [NEW n<=200000; semiprime]; 24099=3*29*277 [NEW n<=200000; multiprime]; 336326=2*337*499 [NEW 200001..3000000; multiprime]; 364634=2*337*541 [NEW 200001..3000000; multiprime]

### k = 28 (target_even, NMAX=24,486,223, hits=18)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 6=2*3 [NEW n<=200000; semiprime]; 12=2^2*3 [NEW n<=200000; multiprime]; 13=13 [NEW n<=200000; prime]; 18=2*3^2 [NEW n<=200000; multiprime]; 36=2^2*3^2 [NEW n<=200000; multiprime]; 54=2*3^3 [NEW n<=200000; multiprime]; 108=2^2*3^3 [NEW n<=200000; multiprime]; 1356=2^2*3*113 [NEW n<=200000; multiprime]; 2041=13*157 [NEW n<=200000; semiprime]; 14562=2*3^2*809 [NEW n<=200000; multiprime]; 24084=2^2*3^3*223 [NEW n<=200000; multiprime]; 38286=2*3^3*709 [NEW n<=200000; multiprime]; 48492=2^2*3^3*449 [NEW n<=200000; multiprime]; 3494412=2^2*3^2*113*859 [NEW n>3000000; multiprime]; 4473836=2^2*47*53*449 [NEW n>3000000; multiprime]; 4689061=13*107*3371 [NEW n>3000000; multiprime]

### k = 30 (target_even, NMAX=24,486,223, hits=13)

2=2 [NEW n<=200000; prime]; 7=7 [NEW n<=200000; prime]; 26=2*13 [NEW n<=200000; semiprime]; 49=7^2 [NEW n<=200000; prime_power]; 238=2*7*17 [NEW n<=200000; multiprime]; 57526=2*7^2*587 [NEW n<=200000; multiprime]; 73843=7^2*11*137 [NEW n<=200000; multiprime]; 143702=2*13*5527 [NEW n<=200000; multiprime]; 876169=7^2*17881 [NEW 200001..3000000; multiprime]; 6588043=7*11*67*1277 [NEW n>3000000; multiprime]; 7930534=2*17*233251 [NEW n>3000000; multiprime]; 12971534=2*37*175291 [NEW n>3000000; multiprime]; 14561758=2*17*359*1193 [NEW n>3000000; multiprime]

### k = 34 (target_even, NMAX=24,486,223, hits=20)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 10=2*5 [NEW n<=200000; semiprime]; 30=2*3*5 [NEW n<=200000; multiprime]; 110=2*5*11 [NEW n<=200000; multiprime]; 330=2*3*5*11 [NEW n<=200000; multiprime]; 1410=2*3*5*47 [NEW n<=200000; multiprime]; 3210=2*3*5*107 [NEW n<=200000; multiprime]; 9570=2*3*5*11*29 [NEW n<=200000; multiprime]; 19410=2*3*5*647 [NEW n<=200000; multiprime]; 126390=2*3*5*11*383 [NEW n<=200000; multiprime]; 150281=67*2243 [NEW n<=200000; semiprime]; 299454=2*3*29*1721 [NEW 200001..3000000; multiprime]; 4743530=2*5*11*29*1487 [NEW n>3000000; multiprime]; 4980413=19*262127 [NEW n>3000000; semiprime]; 9155410=2*5*11*83231 [NEW n>3000000; multiprime]; 9767670=2*3*5*11*29599 [NEW n>3000000; multiprime]; 18652278=2*3*29*107197 [NEW n>3000000; multiprime]; 19288886=2*29*332567 [NEW n>3000000; multiprime]; 19731394=2*383*25759 [NEW n>3000000; multiprime]

### k = 38 (target_even, NMAX=24,486,223, hits=8)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 15=3*5 [NEW n<=200000; semiprime]; 34=2*17 [NEW n<=200000; semiprime]; 578=2*17^2 [NEW n<=200000; multiprime]; 5882=2*17*173 [NEW n<=200000; multiprime]; 86407=71*1217 [NEW n<=200000; semiprime]; 7098418=2*17^2*12281 [NEW n>3000000; multiprime]

### k = 40 (target_even, NMAX=24,486,223, hits=16)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 6=2*3 [NEW n<=200000; semiprime]; 8=2^3 [NEW n<=200000; prime_power]; 12=2^2*3 [NEW n<=200000; multiprime]; 19=19 [NEW n<=200000; prime]; 24=2^3*3 [NEW n<=200000; multiprime]; 156=2^2*3*13 [NEW n<=200000; multiprime]; 312=2^3*3*13 [NEW n<=200000; multiprime]; 16692=2^2*3*13*107 [NEW n<=200000; multiprime]; 99996=2^2*3*13*641 [NEW n<=200000; multiprime]; 1290552=2^3*3*53773 [NEW 200001..3000000; multiprime]; 3319212=2^2*3*13*21277 [NEW n>3000000; multiprime]; 4754856=2^3*3*67*2957 [NEW n>3000000; multiprime]; 8719464=2^3*3*13*27947 [NEW n>3000000; multiprime]; 18537061=29*179*3571 [NEW n>3000000; multiprime]

### k = 44 (target_even, NMAX=24,486,223, hits=18)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 7=7 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 10=2*5 [NEW n<=200000; semiprime]; 28=2^2*7 [NEW n<=200000; multiprime]; 70=2*5*7 [NEW n<=200000; multiprime]; 117=3^2*13 [NEW n<=200000; multiprime]; 1204=2^2*7*43 [NEW n<=200000; multiprime]; 3010=2*5*7*43 [NEW n<=200000; multiprime]; 34281=3^2*13*293 [NEW n<=200000; multiprime]; 57993=3*13*1487 [NEW n<=200000; multiprime]; 113890=2*5*7*1627 [NEW n<=200000; multiprime]; 275716=2^2*7*43*229 [NEW 200001..3000000; multiprime]; 2556716=2^2*19*33641 [NEW 200001..3000000; multiprime]; 4667908=2^2*7*43*3877 [NEW n>3000000; multiprime]; 4731757=97*48781 [NEW n>3000000; semiprime]

### k = 46 (target_even, NMAX=24,486,223, hits=13)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 11=11 [NEW n<=200000; prime]; 14=2*7 [NEW n<=200000; semiprime]; 18=2*3^2 [NEW n<=200000; multiprime]; 287=7*41 [NEW n<=200000; semiprime]; 38586=2*3*59*109 [NEW n<=200000; multiprime]; 202842=2*3^2*59*191 [NEW 200001..3000000; multiprime]; 262098=2*3^2*14561 [NEW 200001..3000000; multiprime]; 476567=7*13*5237 [NEW 200001..3000000; multiprime]; 796523=7*13*8753 [NEW 200001..3000000; multiprime]; 1417361=11*269*479 [NEW 200001..3000000; multiprime]; 15775487=7*13*173357 [NEW n>3000000; multiprime]

### k = 50 (target_even, NMAX=24,486,223, hits=20)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 21=3*7 [NEW n<=200000; semiprime]; 46=2*23 [NEW n<=200000; semiprime]; 147=3*7^2 [NEW n<=200000; multiprime]; 1311=3*19*23 [NEW n<=200000; multiprime]; 4047=3*19*71 [NEW n<=200000; multiprime]; 4389=3*7*11*19 [NEW n<=200000; multiprime]; 7791=3*7^2*53 [NEW n<=200000; multiprime]; 21399=3*7*1019 [NEW n<=200000; multiprime]; 1643561=509*3229 [NEW 200001..3000000; semiprime]; 1989403=13*199*769 [NEW 200001..3000000; multiprime]; 2543203=13*83*2357 [NEW 200001..3000000; multiprime]; 3233171=37*87383 [NEW n>3000000; semiprime]; 3630849=3*23*101*521 [NEW n>3000000; multiprime]; 5858261=23*29*8783 [NEW n>3000000; multiprime]; 16297953=3*7*19*40847 [NEW n>3000000; multiprime]; 17009517=3*7^2*251*461 [NEW n>3000000; multiprime]; 17206359=3*1031*5563 [NEW n>3000000; multiprime]; 17630529=3*7*269*3121 [NEW n>3000000; multiprime]

### k = 52 (target_even, NMAX=24,486,223, hits=11)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 5=5 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 12=2^2*3 [NEW n<=200000; multiprime]; 4044=2^2*3*337 [NEW n<=200000; multiprime]; 46506=2*3*23*337 [NEW n<=200000; multiprime]; 112636=2^2*29*971 [NEW n<=200000; multiprime]; 255012=2^2*3*79*269 [NEW 200001..3000000; multiprime]; 7863277=37*461^2 [NEW n>3000000; multiprime]; 8119513=2293*3541 [NEW n>3000000; semiprime]

### k = 54 (target_even, NMAX=24,486,223, hits=11)

2=2 [NEW n<=200000; prime]; 10=2*5 [NEW n<=200000; semiprime]; 13=13 [NEW n<=200000; prime]; 970=2*5*97 [NEW n<=200000; multiprime]; 4069=13*313 [NEW n<=200000; semiprime]; 14782=2*19*389 [NEW n<=200000; multiprime]; 108058=2*97*557 [NEW n<=200000; multiprime]; 2089874=2*149*7013 [NEW 200001..3000000; multiprime]; 3531133=179*19727 [NEW n>3000000; semiprime]; 3871642=2*601*3221 [NEW n>3000000; multiprime]; 11486074=2*43*133559 [NEW n>3000000; multiprime]

### k = 56 (target_even, NMAX=24,486,223, hits=15)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 8=2^3 [NEW n<=200000; prime_power]; 20=2^2*5 [NEW n<=200000; multiprime]; 26=2*13 [NEW n<=200000; semiprime]; 40=2^3*5 [NEW n<=200000; multiprime]; 220=2^2*5*11 [NEW n<=200000; multiprime]; 440=2^3*5*11 [NEW n<=200000; multiprime]; 1742=2*13*67 [NEW n<=200000; multiprime]; 47660=2^2*5*2383 [NEW n<=200000; multiprime]; 49060=2^2*5*11*223 [NEW n<=200000; multiprime]; 250406=2*13*9631 [NEW 200001..3000000; multiprime]; 570680=2^3*5*11*1297 [NEW 200001..3000000; multiprime]; 1478840=2^3*5*11*3361 [NEW 200001..3000000; multiprime]

### k = 58 (target_even, NMAX=24,486,223, hits=8)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 7=7 [NEW n<=200000; prime]; 59378=2*11*2699 [NEW n<=200000; multiprime]; 169978=2*37*2297 [NEW n<=200000; multiprime]; 2508978=2*3*23*18181 [NEW 200001..3000000; multiprime]; 3858733=23*167771 [NEW n>3000000; semiprime]; 18656197=7*23*115877 [NEW n>3000000; multiprime]

### k = 60 (target_even, NMAX=24,486,223, hits=12)

2=2 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 14=2*7 [NEW n<=200000; semiprime]; 29=29 [NEW n<=200000; prime]; 44=2^2*11 [NEW n<=200000; multiprime]; 119=7*17 [NEW n<=200000; semiprime]; 841=29^2 [NEW n<=200000; prime_power]; 25546=2*53*241 [NEW n<=200000; multiprime]; 30001=19*1579 [NEW n<=200000; semiprime]; 79543=17*4679 [NEW n<=200000; semiprime]; 109508=2^2*7*3911 [NEW n<=200000; multiprime]; 480452=2^2*7*17159 [NEW 200001..3000000; multiprime]

### k = 62 (target_even, NMAX=24,486,223, hits=15)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 45=3^2*5 [NEW n<=200000; multiprime]; 58=2*29 [NEW n<=200000; semiprime]; 345=3*5*23 [NEW n<=200000; multiprime]; 598=2*13*23 [NEW n<=200000; multiprime]; 1185=3*5*79 [NEW n<=200000; multiprime]; 101545=5*23*883 [NEW n<=200000; multiprime]; 129922=2*13*19*263 [NEW n<=200000; multiprime]; 196534=2*13*7559 [NEW n<=200000; multiprime]; 4643722=2*37*62753 [NEW n>3000000; multiprime]; 6403765=5*571*2243 [NEW n>3000000; multiprime]; 11748297=3*11*577*617 [NEW n>3000000; multiprime]

### k = 66 (target_even, NMAX=24,486,223, hits=7)

2=2 [NEW n<=200000; prime]; 62=2*31 [NEW n<=200000; semiprime]; 3007=31*97 [NEW n<=200000; semiprime]; 189247=97*1951 [NEW n<=200000; semiprime]; 804779=29*27751 [NEW 200001..3000000; semiprime]; 1388014=2*41*16927 [NEW 200001..3000000; multiprime]; 11832917=31*381707 [NEW n>3000000; semiprime]

### k = 68 (target_even, NMAX=24,486,223, hits=20)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 4=2^2 [NEW n<=200000; prime_power]; 11=11 [NEW n<=200000; prime]; 15=3*5 [NEW n<=200000; semiprime]; 52=2^2*13 [NEW n<=200000; multiprime]; 75=3*5^2 [NEW n<=200000; multiprime]; 375=3*5^3 [NEW n<=200000; multiprime]; 1635=3*5*109 [NEW n<=200000; multiprime]; 4521=3*11*137 [NEW n<=200000; multiprime]; 5575=5^2*223 [NEW n<=200000; multiprime]; 12975=3*5^2*173 [NEW n<=200000; multiprime]; 23764=2^2*13*457 [NEW n<=200000; multiprime]; 40875=3*5^3*109 [NEW n<=200000; multiprime]; 100875=3*5^3*269 [NEW n<=200000; multiprime]; 313475=5^2*12539 [NEW 200001..3000000; multiprime]; 655611=3*11*19867 [NEW 200001..3000000; multiprime]; 4902711=3*11*29*47*109 [NEW n>3000000; multiprime]; 17706075=3*5^2*47*5023 [NEW n>3000000; multiprime]; 22505775=3*5^2*109*2753 [NEW n>3000000; multiprime]

### k = 70 (target_even, NMAX=24,486,223, hits=6)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 17=17 [NEW n<=200000; prime]; 22=2*11 [NEW n<=200000; semiprime]; 1990362=2*3*11*53*569 [NEW 200001..3000000; multiprime]; 17993382=2*3*11*227*1201 [NEW n>3000000; multiprime]

### k = 74 (target_even, NMAX=24,486,223, hits=14)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 10=2*5 [NEW n<=200000; semiprime]; 14=2*7 [NEW n<=200000; semiprime]; 33=3*11 [NEW n<=200000; semiprime]; 50=2*5^2 [NEW n<=200000; multiprime]; 190=2*5*19 [NEW n<=200000; multiprime]; 350=2*5^2*7 [NEW n<=200000; multiprime]; 1353=3*11*41 [NEW n<=200000; multiprime]; 37150=2*5^2*743 [NEW n<=200000; multiprime]; 151550=2*5^2*7*433 [NEW n<=200000; multiprime]; 379810=2*5*19*1999 [NEW 200001..3000000; multiprime]; 525333=3*41*4271 [NEW 200001..3000000; multiprime]; 1332590=2*5*7*19037 [NEW 200001..3000000; multiprime]

### k = 78 (target_even, NMAX=20,000,000, hits=5)

2=2 [NEW n<=200000; prime]; 19=19 [NEW n<=200000; prime]; 74=2*37 [NEW n<=200000; semiprime]; 115=5*23 [NEW n<=200000; semiprime]; 70682=2*59*599 [NEW n<=200000; multiprime]

### k = 82 (target_even, NMAX=20,000,000, hits=19)

2=2 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 18=2*3^2 [NEW n<=200000; multiprime]; 25=5^2 [NEW n<=200000; prime_power]; 26=2*13 [NEW n<=200000; semiprime]; 54=2*3^3 [NEW n<=200000; multiprime]; 162=2*3^4 [NEW n<=200000; multiprime]; 414=2*3^2*23 [NEW n<=200000; multiprime]; 594=2*3^3*11 [NEW n<=200000; multiprime]; 2438=2*23*53 [NEW n<=200000; multiprime]; 3618=2*3^3*67 [NEW n<=200000; multiprime]; 3798=2*3^2*211 [NEW n<=200000; multiprime]; 178902=2*3^3*3313 [NEW n<=200000; multiprime]; 189342=2*3^2*67*157 [NEW n<=200000; multiprime]; 291461=223*1307 [NEW 200001..3000000; semiprime]; 2579021=107*24103 [NEW 200001..3000000; semiprime]; 11124378=2*3^4*68669 [NEW n>3000000; multiprime]; 15378814=2*11*699037 [NEW n>3000000; multiprime]

### k = 86 (target_even, NMAX=20,000,000, hits=12)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 7=7 [NEW n<=200000; prime]; 39=3*13 [NEW n<=200000; semiprime]; 82=2*41 [NEW n<=200000; semiprime]; 406=2*7*29 [NEW n<=200000; multiprime]; 3934=2*7*281 [NEW n<=200000; multiprime]; 27202=2*7*29*67 [NEW n<=200000; multiprime]; 40399=71*569 [NEW n<=200000; semiprime]; 5890089=3*71*27653 [NEW n>3000000; multiprime]; 14821582=2*41*180751 [NEW n>3000000; multiprime]; 17989977=3*227*26417 [NEW n>3000000; multiprime]

### k = 90 (target_even, NMAX=20,000,000, hits=7)

2=2 [NEW n<=200000; prime]; 11=11 [NEW n<=200000; prime]; 86=2*43 [NEW n<=200000; semiprime]; 6631=19*349 [NEW n<=200000; semiprime]; 18601=11*19*89 [NEW n<=200000; multiprime]; 39121=19*29*71 [NEW n<=200000; multiprime]; 429602=2*79*2719 [NEW 200001..3000000; multiprime]

### k = 94 (target_even, NMAX=20,000,000, hits=9)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 10=2*5 [NEW n<=200000; semiprime]; 23=23 [NEW n<=200000; prime]; 30=2*3*5 [NEW n<=200000; multiprime]; 310=2*5*31 [NEW n<=200000; multiprime]; 930=2*3*5*31 [NEW n<=200000; multiprime]; 229090=2*5*31*739 [NEW 200001..3000000; multiprime]; 8973478=2*757*5927 [NEW n>3000000; multiprime]

### k = 98 (target_even, NMAX=20,000,000, hits=18)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 15=3*5 [NEW n<=200000; semiprime]; 55=5*11 [NEW n<=200000; semiprime]; 94=2*47 [NEW n<=200000; semiprime]; 207=3^2*23 [NEW n<=200000; multiprime]; 495=3^2*5*11 [NEW n<=200000; multiprime]; 923=13*71 [NEW n<=200000; semiprime]; 1537=29*53 [NEW n<=200000; semiprime]; 14495=5*13*223 [NEW n<=200000; multiprime]; 29535=3*5*11*179 [NEW n<=200000; multiprime]; 67535=5*13*1039 [NEW n<=200000; multiprime]; 103179=3*163*211 [NEW n<=200000; multiprime]; 161523=3^2*131*137 [NEW n<=200000; multiprime]; 203395=5*19*2141 [NEW 200001..3000000; multiprime]; 7268495=5*13*67*1669 [NEW n>3000000; multiprime]; 19776819=3*157*199*211 [NEW n>3000000; multiprime]

### k = -6 (target_even, NMAX=20,000,000, hits=3)

2=2 [NEW n<=200000; prime]; 10=2*5 [NEW n<=200000; semiprime]; 1030=2*5*103 [NEW n<=200000; multiprime]

### k = -10 (target_even, NMAX=20,000,000, hits=9)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 14=2*7 [NEW n<=200000; semiprime]; 161=7*23 [NEW n<=200000; semiprime]; 261=3^2*29 [NEW n<=200000; multiprime]; 5727=3*23*83 [NEW n<=200000; multiprime]; 12127=67*181 [NEW n<=200000; semiprime]; 16394=2*7*1171 [NEW n<=200000; multiprime]

### k = -14 (target_even, NMAX=20,000,000, hits=4)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 78=2*3*13 [NEW n<=200000; multiprime]; 6635771=449*14779 [NEW n>3000000; semiprime]

### k = -18 (target_even, NMAX=20,000,000, hits=7)

2=2 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 22=2*11 [NEW n<=200000; semiprime]; 25=5^2 [NEW n<=200000; prime_power]; 725=5^2*29 [NEW n<=200000; multiprime]; 1825=5^2*73 [NEW n<=200000; multiprime]; 7925=5^2*317 [NEW n<=200000; multiprime]

### k = -22 (target_even, NMAX=20,000,000, hits=10)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 15=3*5 [NEW n<=200000; semiprime]; 26=2*13 [NEW n<=200000; semiprime]; 338=2*13^2 [NEW n<=200000; multiprime]; 9542=2*13*367 [NEW n<=200000; multiprime]; 14066=2*13*541 [NEW n<=200000; multiprime]; 16395=3*5*1093 [NEW n<=200000; multiprime]; 103515=3*5*67*103 [NEW n<=200000; multiprime]; 860953=37*23269 [NEW 200001..3000000; semiprime]

### k = -26 (target_even, NMAX=20,000,000, hits=32)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 7=7 [NEW n<=200000; prime]; 10=2*5 [NEW n<=200000; semiprime]; 18=2*3^2 [NEW n<=200000; multiprime]; 30=2*3*5 [NEW n<=200000; multiprime]; 50=2*5^2 [NEW n<=200000; multiprime]; 54=2*3^3 [NEW n<=200000; multiprime]; 70=2*5*7 [NEW n<=200000; multiprime]; 90=2*3^2*5 [NEW n<=200000; multiprime]; 150=2*3*5^2 [NEW n<=200000; multiprime]; 187=11*17 [NEW n<=200000; semiprime]; 270=2*3^3*5 [NEW n<=200000; multiprime]; 450=2*3^2*5^2 [NEW n<=200000; multiprime]; 1003=17*59 [NEW n<=200000; semiprime]; 1110=2*3*5*37 [NEW n<=200000; multiprime]; 1350=2*3^3*5^2 [NEW n<=200000; multiprime]; 2538=2*3^3*47 [NEW n<=200000; multiprime]; 17478=2*3^2*971 [NEW n<=200000; multiprime]; 19170=2*3^3*5*71 [NEW n<=200000; multiprime]; 20070=2*3^2*5*223 [NEW n<=200000; multiprime]; 21510=2*3^2*5*239 [NEW n<=200000; multiprime]; 133150=2*5^2*2663 [NEW n<=200000; multiprime]; 177050=2*5^2*3541 [NEW n<=200000; multiprime]; 540570=2*3*5*37*487 [NEW 200001..3000000; multiprime]; 565650=2*3^3*5^2*419 [NEW 200001..3000000; multiprime]; 1361070=2*3^3*5*71^2 [NEW 200001..3000000; multiprime]; 1934670=2*3*5*64489 [NEW 200001..3000000; multiprime]; 3040794=2*3^3*56311 [NEW n>3000000; multiprime]; 5595510=2*3*5*37*71^2 [NEW n>3000000; multiprime]; 11241430=2*5*71^2*223 [NEW n>3000000; multiprime]; 18365850=2*3^2*5^2*40813 [NEW n>3000000; multiprime]

### k = -30 (target_even, NMAX=20,000,000, hits=6)

2=2 [NEW n<=200000; prime]; 34=2*17 [NEW n<=200000; semiprime]; 3634=2*23*79 [NEW n<=200000; multiprime]; 17578=2*11*17*47 [NEW n<=200000; multiprime]; 28282=2*79*179 [NEW n<=200000; multiprime]; 46138=2*17*23*59 [NEW n<=200000; multiprime]

### k = -34 (target_even, NMAX=20,000,000, hits=8)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 21=3*7 [NEW n<=200000; semiprime]; 38=2*19 [NEW n<=200000; semiprime]; 273=3*7*13 [NEW n<=200000; multiprime]; 483=3*7*23 [NEW n<=200000; multiprime]; 3507=3*7*167 [NEW n<=200000; multiprime]; 5421=3*13*139 [NEW n<=200000; multiprime]

### k = -38 (target_even, NMAX=20,000,000, hits=15)

2=2 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 14=2*7 [NEW n<=200000; semiprime]; 102=2*3*17 [NEW n<=200000; multiprime]; 581=7*83 [NEW n<=200000; semiprime]; 1639=11*149 [NEW n<=200000; semiprime]; 1734=2*3*17^2 [NEW n<=200000; multiprime]; 4046=2*7*17^2 [NEW n<=200000; multiprime]; 8126=2*17*239 [NEW n<=200000; multiprime]; 34646=2*17*1019 [NEW n<=200000; multiprime]; 133246=2*17*3919 [NEW n<=200000; multiprime]; 5414743=647*8369 [NEW n>3000000; semiprime]; 8308614=2*3*17*81457 [NEW n>3000000; multiprime]; 13732019=7*263*7459 [NEW n>3000000; multiprime]

### k = -42 (target_even, NMAX=20,000,000, hits=10)

2=2 [NEW n<=200000; prime]; 11=11 [NEW n<=200000; prime]; 46=2*23 [NEW n<=200000; semiprime]; 1058=2*23^2 [NEW n<=200000; multiprime]; 24334=2*23^3 [NEW n<=200000; multiprime]; 29489=37*797 [NEW n<=200000; semiprime]; 30406=2*23*661 [NEW n<=200000; multiprime]; 53429=23^2*101 [NEW n<=200000; multiprime]; 367655=5*23^2*139 [NEW 200001..3000000; multiprime]; 14301898=2*13*550073 [NEW n>3000000; multiprime]

### k = -46 (target_even, NMAX=20,000,000, hits=13)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 10=2*5 [NEW n<=200000; semiprime]; 279=3^2*31 [NEW n<=200000; multiprime]; 1070=2*5*107 [NEW n<=200000; multiprime]; 4154=2*31*67 [NEW n<=200000; multiprime]; 12386=2*11*563 [NEW n<=200000; multiprime]; 17849=13*1373 [NEW n<=200000; semiprime]; 50189=31*1619 [NEW n<=200000; semiprime]; 551374=2*37*7451 [NEW 200001..3000000; multiprime]; 845746=2*11*37*1039 [NEW 200001..3000000; multiprime]; 12661126=2*149*42487 [NEW n>3000000; multiprime]

### k = -50 (target_even, NMAX=20,000,000, hits=7)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 13=13 [NEW n<=200000; prime]; 114=2*3*19 [NEW n<=200000; multiprime]; 16166=2*59*137 [NEW n<=200000; multiprime]; 9872034=2*3*107*15377 [NEW n>3000000; multiprime]; 15112038=2*3*107*23539 [NEW n>3000000; multiprime]

### k = -54 (target_even, NMAX=20,000,000, hits=20)

2=2 [NEW n<=200000; prime]; 7=7 [NEW n<=200000; prime]; 58=2*29 [NEW n<=200000; semiprime]; 91=7*13 [NEW n<=200000; semiprime]; 247=13*19 [NEW n<=200000; semiprime]; 403=13*31 [NEW n<=200000; semiprime]; 1273=19*67 [NEW n<=200000; semiprime]; 28483=7*13*313 [NEW n<=200000; multiprime]; 29149=103*283 [NEW n<=200000; semiprime]; 34813=31*1123 [NEW n<=200000; semiprime]; 115066=2*7*8219 [NEW n<=200000; multiprime]; 115567=163*709 [NEW n<=200000; semiprime]; 199633=7*19^2*79 [NEW n<=200000; multiprime]; 277609=19^2*769 [NEW 200001..3000000; multiprime]; 452317=43*67*157 [NEW 200001..3000000; multiprime]; 1137727=67*16981 [NEW 200001..3000000; semiprime]; 3752623=7*229*2341 [NEW n>3000000; multiprime]; 4986601=37*307*439 [NEW n>3000000; multiprime]; 9490138=2*7*701*967 [NEW n>3000000; multiprime]; 10012639=7*13*19*5791 [NEW n>3000000; multiprime]

### k = -58 (target_even, NMAX=20,000,000, hits=8)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 33=3*11 [NEW n<=200000; semiprime]; 62=2*31 [NEW n<=200000; semiprime]; 143=11*13 [NEW n<=200000; semiprime]; 68902=2*47*733 [NEW n<=200000; multiprime]; 82065=3*5*5471 [NEW n<=200000; multiprime]

### k = -62 (target_even, NMAX=20,000,000, hits=18)

2=2 [NEW n<=200000; prime]; 6=2*3 [NEW n<=200000; semiprime]; 18=2*3^2 [NEW n<=200000; multiprime]; 22=2*11 [NEW n<=200000; semiprime]; 42=2*3*7 [NEW n<=200000; multiprime]; 126=2*3^2*7 [NEW n<=200000; multiprime]; 235=5*47 [NEW n<=200000; semiprime]; 462=2*3*7*11 [NEW n<=200000; multiprime]; 17514=2*3^2*7*139 [NEW n<=200000; multiprime]; 33894=2*3^2*7*269 [NEW n<=200000; multiprime]; 37458=2*3^2*2081 [NEW n<=200000; multiprime]; 54035=5*101*107 [NEW n<=200000; multiprime]; 195174=2*3^2*7*1549 [NEW n<=200000; multiprime]; 257082=2*3*7*6121 [NEW 200001..3000000; multiprime]; 985026=2*3*7*47*499 [NEW 200001..3000000; multiprime]; 1746978=2*3*491*593 [NEW 200001..3000000; multiprime]; 2817889=41*68729 [NEW 200001..3000000; semiprime]; 9466182=2*3^2*11*47809 [NEW n>3000000; multiprime]

### k = -66 (target_even, NMAX=20,000,000, hits=7)

2=2 [NEW n<=200000; prime]; 10=2*5 [NEW n<=200000; semiprime]; 14=2*7 [NEW n<=200000; semiprime]; 17=17 [NEW n<=200000; prime]; 1090=2*5*109 [NEW n<=200000; multiprime]; 106358=2*7*71*107 [NEW n<=200000; multiprime]; 2727089=17*19*8443 [NEW 200001..3000000; multiprime]

### k = -70 (target_even, NMAX=20,000,000, hits=6)

2=2 [NEW n<=200000; prime]; 3=3 [NEW n<=200000; prime]; 39=3*13 [NEW n<=200000; semiprime]; 74=2*37 [NEW n<=200000; semiprime]; 507=3*13^2 [NEW n<=200000; multiprime]; 489646=2*47*5209 [NEW 200001..3000000; multiprime]

### k = 3 (target_odd, NMAX=24,486,223, hits=0)

No hits.

### k = 5 (target_odd, NMAX=24,486,223, hits=2)

3=3 [NEW n<=200000; prime]; 19147=41*467 [NEW n<=200000; semiprime]

### k = 7 (target_odd, NMAX=24,486,223, hits=4)

5=5 [NEW n<=200000; prime]; 25=5^2 [NEW n<=200000; prime_power]; 1727=11*157 [NEW n<=200000; semiprime]; 3830879=13*103*2861 [NEW n>3000000; multiprime]

### k = 9 (target_odd, NMAX=24,486,223, hits=3)

7=7 [NEW n<=200000; prime]; 2228071=17*131063 [NEW 200001..3000000; semiprime]; 16888457=239*70663 [NEW n>3000000; semiprime]

### k = 11 (target_odd, NMAX=24,486,223, hits=2)

3=3 [NEW n<=200000; prime]; 262279=353*743 [NEW 200001..3000000; semiprime]

### k = 13 (target_odd, NMAX=24,486,223, hits=3)

11=11 [NEW n<=200000; prime]; 95=5*19 [NEW n<=200000; semiprime]; 4834519=59*67*1223 [NEW n>3000000; multiprime]

### k = 15 (target_odd, NMAX=24,486,223, hits=3)

13=13 [NEW n<=200000; prime]; 481=13*37 [NEW n<=200000; semiprime]; 44669=19*2351 [NEW n<=200000; semiprime]

### k = 17 (target_odd, NMAX=24,486,223, hits=8)

3=3 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 45=3^2*5 [NEW n<=200000; multiprime]; 99=3^2*11 [NEW n<=200000; multiprime]; 53559=3^2*11*541 [NEW n<=200000; multiprime]; 1143357=3*173*2203 [NEW 200001..3000000; multiprime]; 2027985=3*5*353*383 [NEW 200001..3000000; multiprime]

### k = 19 (target_odd, NMAX=20,000,000, hits=4)

17=17 [NEW n<=200000; prime]; 2873=13^2*17 [NEW n<=200000; multiprime]; 10081=17*593 [NEW n<=200000; semiprime]; 3345113=593*5641 [NEW n>3000000; semiprime]

### k = 21 (target_odd, NMAX=20,000,000, hits=2)

19=19 [NEW n<=200000; prime]; 3175999=1069*2971 [NEW n>3000000; semiprime]

### k = 23 (target_odd, NMAX=20,000,000, hits=5)

3=3 [NEW n<=200000; prime]; 7=7 [NEW n<=200000; prime]; 15=3*5 [NEW n<=200000; semiprime]; 555=3*5*37 [NEW n<=200000; multiprime]; 80481=3*139*193 [NEW n<=200000; multiprime]

### k = 25 (target_odd, NMAX=20,000,000, hits=2)

23=23 [NEW n<=200000; prime]; 95921=7*71*193 [NEW n<=200000; multiprime]

### k = 29 (target_odd, NMAX=20,000,000, hits=8)

3=3 [NEW n<=200000; prime]; 21=3*7 [NEW n<=200000; semiprime]; 777=3*7*37 [NEW n<=200000; multiprime]; 56679=3*7*2699 [NEW n<=200000; multiprime]; 274197=3*7*11*1187 [NEW 200001..3000000; multiprime]; 2359749=3*7*37*3037 [NEW 200001..3000000; multiprime]; 2804637=3*11*37*2297 [NEW 200001..3000000; multiprime]; 4657821=3*7*293*757 [NEW n>3000000; multiprime]

### k = 31 (target_odd, NMAX=20,000,000, hits=2)

29=29 [NEW n<=200000; prime]; 140039=131*1069 [NEW n<=200000; semiprime]

### k = 33 (target_odd, NMAX=20,000,000, hits=1)

31=31 [NEW n<=200000; prime]

### k = 35 (target_odd, NMAX=20,000,000, hits=11)

3=3 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 11=11 [NEW n<=200000; prime]; 477=3^2*53 [NEW n<=200000; multiprime]; 671=11*61 [NEW n<=200000; semiprime]; 41817=3*53*263 [NEW n<=200000; multiprime]; 111771=3^2*11*1129 [NEW n<=200000; multiprime]; 683147=31*22037 [NEW 200001..3000000; semiprime]; 893541=3*11*27077 [NEW 200001..3000000; multiprime]; 901077=3*31*9689 [NEW 200001..3000000; multiprime]; 3261731=11*61*4861 [NEW n>3000000; multiprime]

### k = 37 (target_odd, NMAX=20,000,000, hits=4)

5=5 [NEW n<=200000; prime]; 7=7 [NEW n<=200000; prime]; 91=7*13 [NEW n<=200000; semiprime]; 14364571=13*179*6173 [NEW n>3000000; multiprime]

### k = 39 (target_odd, NMAX=20,000,000, hits=4)

37=37 [NEW n<=200000; prime]; 623=7*89 [NEW n<=200000; semiprime]; 62771=41*1531 [NEW n<=200000; semiprime]; 8176423=797*10259 [NEW n>3000000; semiprime]

### k = 41 (target_odd, NMAX=20,000,000, hits=6)

3=3 [NEW n<=200000; prime]; 13=13 [NEW n<=200000; prime]; 33=3*11 [NEW n<=200000; semiprime]; 2453=11*223 [NEW n<=200000; semiprime]; 35457=3*53*223 [NEW n<=200000; multiprime]; 584349=3*109*1787 [NEW 200001..3000000; multiprime]

### k = 43 (target_odd, NMAX=20,000,000, hits=5)

41=41 [NEW n<=200000; prime]; 55=5*11 [NEW n<=200000; semiprime]; 275=5^2*11 [NEW n<=200000; multiprime]; 935=5*11*17 [NEW n<=200000; multiprime]; 7871=17*463 [NEW n<=200000; semiprime]

### k = 45 (target_odd, NMAX=20,000,000, hits=2)

43=43 [NEW n<=200000; prime]; 345119=563*613 [NEW 200001..3000000; semiprime]

### k = 47 (target_odd, NMAX=20,000,000, hits=6)

3=3 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 39=3*13 [NEW n<=200000; semiprime]; 1131=3*13*29 [NEW n<=200000; multiprime]; 12585=3*5*839 [NEW n<=200000; multiprime]; 143321=251*571 [NEW n<=200000; semiprime]

### k = 49 (target_odd, NMAX=20,000,000, hits=3)

47=47 [NEW n<=200000; prime]; 943=23*41 [NEW n<=200000; semiprime]; 1075439=97*11087 [NEW 200001..3000000; semiprime]

### k = -5 (target_odd, NMAX=20,000,000, hits=8)

7=7 [NEW n<=200000; prime]; 133=7*19 [NEW n<=200000; semiprime]; 1517=37*41 [NEW n<=200000; semiprime]; 11761=19*619 [NEW n<=200000; semiprime]; 676333=7*53*1823 [NEW 200001..3000000; multiprime]; 1484413=7*19*11161 [NEW 200001..3000000; multiprime]; 3627557=41*103*859 [NEW n>3000000; multiprime]; 10289371=167*61613 [NEW n>3000000; semiprime]

### k = -7 (target_odd, NMAX=20,000,000, hits=4)

3=3 [NEW n<=200000; prime]; 15=3*5 [NEW n<=200000; semiprime]; 75=3*5^2 [NEW n<=200000; multiprime]; 6308237=13*139*3491 [NEW n>3000000; multiprime]

### k = -9 (target_odd, NMAX=20,000,000, hits=5)

11=11 [NEW n<=200000; prime]; 121=11^2 [NEW n<=200000; prime_power]; 323=17*19 [NEW n<=200000; semiprime]; 117283=17*6899 [NEW n<=200000; semiprime]; 432091=11^2*3571 [NEW 200001..3000000; multiprime]

### k = -11 (target_odd, NMAX=20,000,000, hits=1)

13=13 [NEW n<=200000; prime]

### k = -13 (target_odd, NMAX=20,000,000, hits=6)

3=3 [NEW n<=200000; prime]; 5=5 [NEW n<=200000; prime]; 21=3*7 [NEW n<=200000; semiprime]; 105=3*5*7 [NEW n<=200000; multiprime]; 3345=3*5*223 [NEW n<=200000; multiprime]; 419433=3*7*19973 [NEW 200001..3000000; multiprime]

### k = -15 (target_odd, NMAX=20,000,000, hits=5)

17=17 [NEW n<=200000; prime]; 3679=13*283 [NEW n<=200000; semiprime]; 785041=47*16703 [NEW 200001..3000000; semiprime]; 1664981=491*3391 [NEW 200001..3000000; semiprime]; 17463667=13*37*36307 [NEW n>3000000; multiprime]

### k = -17 (target_odd, NMAX=20,000,000, hits=4)

19=19 [NEW n<=200000; prime]; 35=5*7 [NEW n<=200000; semiprime]; 203=7*29 [NEW n<=200000; semiprime]; 12017=61*197 [NEW n<=200000; semiprime]

### k = -19 (target_odd, NMAX=20,000,000, hits=15)

3=3 [NEW n<=200000; prime]; 7=7 [NEW n<=200000; prime]; 9=3^2 [NEW n<=200000; prime_power]; 49=7^2 [NEW n<=200000; prime_power]; 299=13*23 [NEW n<=200000; semiprime]; 343=7^3 [NEW n<=200000; prime_power]; 531=3^2*59 [NEW n<=200000; multiprime]; 629=17*37 [NEW n<=200000; semiprime]; 10339=7^2*211 [NEW n<=200000; multiprime]; 20077=17*1181 [NEW n<=200000; semiprime]; 22057=7*23*137 [NEW n<=200000; multiprime]; 63847=7^2*1303 [NEW n<=200000; multiprime]; 2360481=3*47*16741 [NEW 200001..3000000; multiprime]; 12151489=7*137*12671 [NEW n>3000000; multiprime]; 13929181=7^2*284269 [NEW n>3000000; multiprime]

### k = -21 (target_odd, NMAX=20,000,000, hits=1)

23=23 [NEW n<=200000; prime]

### k = -25 (target_odd, NMAX=20,000,000, hits=3)

3=3 [NEW n<=200000; prime]; 33=3*11 [NEW n<=200000; semiprime]; 3330723=3*11*100931 [NEW n>3000000; multiprime]

### k = -27 (target_odd, NMAX=20,000,000, hits=5)

29=29 [NEW n<=200000; prime]; 295=5*59 [NEW n<=200000; semiprime]; 7139=11^2*59 [NEW n<=200000; multiprime]; 500819=11^2*4139 [NEW 200001..3000000; multiprime]; 5942189=11^2*49109 [NEW n>3000000; multiprime]

### k = -29 (target_odd, NMAX=20,000,000, hits=2)

31=31 [NEW n<=200000; prime]; 1502261=47*31963 [NEW 200001..3000000; semiprime]

---

Machine-readable full data (every hit, factorization as `[prime,exp]` pairs, shape flags, per-stage timing): `computational/phase47_search.json`. Reproduce: `python research/phase47/computational/phase47_search.py [--budget-seconds N]`.
