import re
s = open('erdos-479-research/research/erdos479_forum.html', encoding='utf-8').read()
for m in re.findall(r'href=["\']([^"\']+)["\']', s):
    if any(w in m.lower() for w in ['tang', 'github', 'pdf', 'oeis', 'arxiv', 'note', 'wiki']):
        print(m)
