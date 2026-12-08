import json, math
d = json.load(open('research/phase31/computational/phase31_dyadic.json'))
print("d phi omega_bound_mixed omega_actual complete maxprime sum_p/logp log2Phi")
for r in d['cyclotomic']:
    if r['d'] <= 36:
        print(r['d'], r['phi_d'], r['omega_bound_mixed'], r.get('omega_actual'), r.get('factor_complete'),
              r.get('max_prime_divisor'), (round(r['sum_p_over_logp_over_prime_divisors'],1) if 'sum_p_over_logp_over_prime_divisors' in r else None),
              round(r['log2Phi'],2))
print("checks all:", all(r['check_3phi_le_Phi_le_5phi'] and r['check_Phi_le_4d'] for r in d['cyclotomic']))
print("max log2Phi/phi for d>=3:", max(r['log2Phi']/r['phi_d'] for r in d['cyclotomic'] if r['d'] >= 3))
print("t mainmu frac k18", d['t_histogram']['18']['mainmu_frac'])
print("t mainmu frac k36", d['t_histogram']['36']['mainmu_frac'])
for k in ('18','36'):
    print(k, "cfit", d['cfit_MainMu_over_lnX_at_XMAX'][k])
    for cp in d['checkpoints'][k]:
        print(k, cp['X'], "S", round(cp['S'],4), "MainMu", round(cp['MainMu'],4),
              "MainMu/(lnX*loglogX)", round(cp['MainMu']/(cp['lnX']*math.log(cp['lnX'])),4))
