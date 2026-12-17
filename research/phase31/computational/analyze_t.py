import json
d = json.load(open('research/phase31/computational/phase31_s1_dyadic.json'))
for k in ('18', '36'):
    th = d['t_histogram'][k]
    print(k, {kk: th[kk] for kk in ('mean_t', 'mean_t_mainmu_weighted', 'frac_t_gt_16',
                                    'mainmu_frac_t_gt_16', 'frac_t_gt_100', 'frac_t_le_3',
                                    'frac_t_le_6', 'frac_t_le_12')})
