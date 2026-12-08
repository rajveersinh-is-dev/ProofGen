import json, pathlib, math
d=json.loads(pathlib.Path('research/phase17/computational/phase17_hd_divergence2.json').read_text())
for k,v in d['per_k'].items():
    recs=[r for r in v['records'] if r['p']<=100000]
    main=sum(r['omega_lb']/r['phi_d'] for r in recs)
    mainT=sum(r['omega_trial']/r['phi_d'] for r in recs)
    sqrtmain=sum(math.sqrt(r['omega_lb']/r['phi_d']) if r['omega_lb']>0 else 0 for r in recs)
    nuT=sum(r['nu_trial'] for r in recs)
    n=len(recs)
    phi_vals=sorted(r['phi_d'] for r in recs)
    maxmain=max(r['omega_lb']/r['phi_d'] for r in recs)
    print(f"k={k} n={n} Main_lb={main:.4f} Main_trial={mainT:.4f} sum_sqrt_mainlb={sqrtmain:.2f} ratio_sqrt={sqrtmain/main if main else 0:.2f} nu_trial={nuT} phi_med={phi_vals[len(phi_vals)//2]} phi_min={phi_vals[0]} maxmainlb={maxmain:.4f}")
    for lo,hi in [(1,2),(3,10),(11,100),(101,1000),(1001,10**9)]:
        subset=[r for r in recs if lo<=r['phi_d']<=hi]
        if subset:
            print(f"  phi {lo}-{hi}: count={len(subset)} mainlb={sum(r['omega_lb']/r['phi_d'] for r in subset):.4f} nuT={sum(r['nu_trial'] for r in subset)} maintrial={sum(r['omega_trial']/r['phi_d'] for r in subset):.4f}")
    # deviation trial
    dev=sum(abs(r['nu_trial']-r['omega_trial']/r['phi_d']) for r in recs)
    print(f"  DevTrial={dev:.4f} Dev/MainTrial={dev/mainT if mainT else 0:.3f} Dev/MainLb={dev/main if main else 0:.3f}")
    # L2 lb for truncated trial set: sqrt(max(phi*w-w^2,0))/phi
    l2=0.0
    for r in recs:
        w=r['omega_trial']; phi=r['phi_d']
        if phi*w-w*w>0: l2+=math.sqrt(phi*w-w*w)/phi
    print(f"  L2lb_trial_sum={l2:.4f} ratio_to_MainTrial={l2/mainT if mainT else 0:.3f}")
