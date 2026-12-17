import json
d = json.load(open('research/phase31/computational/phase31_dyadic.json'))
for k in ('18', '36'):
    print('k=', k)
    for j in range(4):
        lb = d['low_blocks'][k][str(j)]
        print(' block j=', j, 'd=', lb['block_d_range'], 'const=', lb['block_constant'])
        for r in lb['rows']:
            print('  ', r)
