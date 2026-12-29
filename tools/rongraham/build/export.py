"""Export the paper graph for the website timeline. stdlib only.
python3 tools/rongraham/build/export.py [out-dir]  ->  <out-dir>/data/graph.json (default tools/rongraham/site); reads $RON_GRAHAM/brain (default ~/devel/ron-graham)
Edges point from the LATER paper (s) to the EARLIER paper (t).
class "mentioned": Graham's paper itself cites the other (from the note sections 'Cites own earlier work' / 'Cited by').
class "found": a connection recorded by the project's readers (typed links)."""
import json, os, re, sys, collections
ROOT = os.environ.get('RON_GRAHAM', os.path.expanduser('~/devel/ron-graham'))
OUT = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'site')
B = os.path.join(ROOT, 'brain'); ZK = os.path.join(B, 'zk')
cat = {}
for l in open(os.path.join(B, 'corpus/catalog.jsonl')):
    c = json.loads(l); cat[c['id']] = c
notes = {f[:-3]: open(os.path.join(ZK, 'papers', f)).read() for f in os.listdir(os.path.join(ZK, 'papers')) if f.endswith('.md')}

def front(t):
    m = re.match(r'^---\n(.*?)\n---\n', t, re.S); d = {}
    if m:
        for line in m.group(1).split('\n'):
            if ':' in line and not line.startswith(' '):
                k, v = line.split(':', 1); d[k.strip()] = scalar(v)
    return d

def scalar(v):
    """A YAML scalar: drop surrounding quotes, or a trailing ' # comment' (a '#' inside text, e.g. '#R13', stays)."""
    v = v.strip()
    if v[:1] in ('"', "'") and v.find(v[0], 1) > 0:
        return v[1:v.find(v[0], 1)]
    m = re.search(r'\s#(\s|$)', v)
    return (v[:m.start()] if m else v).strip()

def year_of(pid, fm):
    m = re.match(r'P-(\d{4})', pid)
    if m: return int(m.group(1))
    try: return int(str(fm.get('year', '')).strip()[:4])
    except ValueError: return None

def lst(v):
    v = v.strip()
    if v.startswith('['): v = v[1:-1]
    return [x.strip().strip('"\'') for x in v.split(',') if x.strip()]

# findings ledger rows that mention a paper
findings = collections.defaultdict(list)
for line in open(os.path.join(ZK, '_log/FINDINGS.md')):
    if not line.startswith('|'): continue
    cells = [c.strip() for c in line.strip().strip('|').split('|')]
    if not cells or not re.fullmatch(r'\d+', cells[0]): continue
    for short in set(re.findall(r'(?<![\d_])(\d{4}_\d{2}[a-z]?)(?![\d])', cells[2] if len(cells) > 2 else '')):
        findings[short].append(dict(n=int(cells[0]), claim=cells[2][:400], kind=cells[3] if len(cells) > 3 else '',
                                    status=' | '.join(cells[4:])[:600] if len(cells) > 4 else ''))

def errata_list(t):
    """Substantive bullet items under the note's errata headings (added for the timeline).
    'None.' / 'No errors found' bullets are skipped; each item is cut to one short line."""
    out = []
    for sec in re.split(r'^## ', t, flags=re.M)[1:]:
        if 'rrat' not in sec.split('\n')[0]: continue
        for line in sec.split('\n')[1:]:
            if not line.startswith('- ') or re.match(r'-\s*\**\s*(none|no |nothing)', line, re.I): continue
            s = re.sub(r'\[\[([^\]|#]+)(?:[|#][^\]]*)?\]\]', r'\1', line[2:])
            s = re.sub(r'(/Users|/private|/tmp)/\S+', '', s)
            s = re.sub(r'\s+', ' ', s).strip()
            out.append(s if len(s) <= 220 else s[:217].rsplit(' ', 1)[0] + ' …')
    return out

UCSD = json.load(open(os.path.join(B, 'corpus/ucsd_urls.json')))['urls']
nodes = []
for pid, t in notes.items():
    fm = front(t); src = fm.get('source', '').replace('.pdf', '')
    c = cat.get(src) or cat.get(pid[2:]) or {}
    y = year_of(pid, fm) or c.get('year')
    secs = [h.strip() for h in re.findall(r'^## (.+)$', t, re.M)]
    errata = sum(1 for h in secs if 'rrat' in h)
    el = errata_list(t)
    nodes.append(dict(id=pid, year=y, title=fm.get('title') or c.get('title', ''),
        authors=lst(fm.get('authors', '')) or c.get('authors', []), venue=fm.get('venue') or c.get('venue', ''),
        kind=c.get('kind', fm.get('kind', '')), hubs=lst(fm.get('hubs', '')),
        findings=findings.get(re.match(r'P-(\d{4}_\d{2}[a-z]?)', pid).group(1) if re.match(r'P-\d{4}_\d{2}', pid) else '', []), errata_sections=errata,
        words=len(t.split()),
        errata_items=len(el), errata=el,
        source_url=UCSD.get(src) or UCSD.get(pid[2:]) or UCSD.get(re.sub(r'^P-\d{4}-', '', pid))))
ids = {n['id'] for n in nodes}; year = {n['id']: n['year'] for n in nodes}

edges = {}
def add(a, b, cls, typ, why):
    if a == b or a not in ids or b not in ids or not year[a] or not year[b]: return
    s, t_ = (a, b) if (year[a], a) >= (year[b], b) else (b, a)
    k = (s, t_, cls, typ)
    if k not in edges: edges[k] = dict(s=s, t=t_, cls=cls, type=typ, why=why[:300], recorded_in=[a])
    elif a not in edges[k]['recorded_in']: edges[k]['recorded_in'].append(a)

for pid, t in notes.items():
    for sec in re.split(r'^## ', t, flags=re.M)[1:]:
        head = sec.split('\n')[0].strip().lower()
        for line in sec.split('\n')[1:]:
            for m in re.finditer(r'\[\[(P-[^\]|#]+)', line):
                q = m.group(1)
                why = re.sub(r'\s+', ' ', line.split(']]', 1)[-1]).strip(' —-:')
                if head.startswith('cites own earlier') or head.startswith('cited by'):
                    add(pid, q, 'mentioned', 'cites', why)
                elif head.startswith('links') or head.startswith('incoming'):
                    k = re.search(r'`([a-z?-]+)`', line)
                    if k and k.group(1) not in ('cites', 'cited-by'):
                        add(pid, q, 'found', k.group(1).rstrip('?') + ('?' if k.group(1).endswith('?') else ''), why)

# strict classification of uncited-precedent pairs (writing/04-forgotten.md table)
cls04 = {}; why04 = {}
f04 = os.path.join(B, 'writing/04-forgotten.md')
if os.path.exists(f04):
    for m in re.finditer(r'^\|\s*\d+\s*\|\s*(\S+)\s*⇐\s*(\S+)\s*\|\s*\d+\s*\|\s*\*\*([ABCD])\*\*', open(f04).read(), re.M):
        cls04[('P-' + m.group(1), 'P-' + m.group(2))] = m.group(3)
    # one-line verdict ("Why" column) of the same table, added for the timeline
    for m in re.finditer(r'^\|\s*\d+\s*\|\s*(\S+)\s*⇐\s*(\S+)\s*\|\s*\d+\s*\|\s*\*\*[ABCD]\*\*\s*\|\s*(.*?)\s*\|\s*$', open(f04).read(), re.M):
        why04[('P-' + m.group(1), 'P-' + m.group(2))] = m.group(3)[:300]
E = list(edges.values())
for e in E:
    if e['type'] == 'uncited-precedent':
        e['strict_class'] = cls04.get((e['s'], e['t']))
        if (e['s'], e['t']) in why04: e['strict_why'] = why04[(e['s'], e['t'])]
out = dict(generated_by='site/build/export.py', nodes=sorted(nodes, key=lambda n: (n['year'] or 0, n['id'])), edges=E,
           hubs=sorted({h for n in nodes for h in n['hubs']}))
os.makedirs(os.path.join(OUT, 'data'), exist_ok=True)
json.dump(out, open(os.path.join(OUT, 'data/graph.json'), 'w'), ensure_ascii=False, indent=0)
# Same data as a script, so the timeline also works from file:// (where fetch() of a local file is blocked).
with open(os.path.join(OUT, 'data/graph.js'), 'w') as f:
    f.write('window.GRAPH_DATA=' + json.dumps(out, ensure_ascii=False, separators=(',', ':')) + ';\n')
print('nodes', len(nodes), 'edges', len(E), collections.Counter((e['cls'], e['type']) for e in E).most_common(20))
print('strict-classified uncited pairs', sum(1 for e in E if e.get('strict_class')), 'papers with findings', sum(1 for n in nodes if n['findings']), 'finding refs', sum(len(n['findings']) for n in nodes))
