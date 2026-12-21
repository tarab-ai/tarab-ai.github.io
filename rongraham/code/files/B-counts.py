#!/usr/bin/env python3
"""B-counts.py — counts behind portrait/B-habits-of-mind.md.

Stdlib only. Reads brain/zk/ (papers, techniques, questions, results, hubs) and prints
the tables cited in the essay. Run:  python3 B-counts.py
All classifications are keyword heuristics over the reader-written notes; the essay
says where a number is a heuristic.
"""
import os, re, statistics, unicodedata
from collections import Counter, defaultdict

ZK = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'zk')
LINK = re.compile(r'\[\[([A-Z]-[^\]|#]+)')


def read_notes(folder):
    out = {}
    d = os.path.join(ZK, folder)
    for fn in sorted(os.listdir(d)):
        if not fn.endswith('.md'):
            continue
        txt = open(os.path.join(d, fn), encoding='utf-8').read()
        fm, body = {}, txt
        if txt.startswith('---'):
            end = txt.find('\n---', 3)
            for line in txt[3:end].splitlines():
                if ':' in line and not line.startswith(' '):
                    k, v = line.split(':', 1)
                    fm[k.strip()] = v.strip()
            body = txt[end + 4:]
        out[fn[:-3]] = (fm, body)
    return out


def sections(body):
    secs, cur = {}, '_top'
    for line in body.splitlines():
        if line.startswith('## '):
            cur = line[3:].strip()
            secs.setdefault(cur, [])
        else:
            secs.setdefault(cur, []).append(line)
    return {k: '\n'.join(v) for k, v in secs.items()}


def strip_comment(v):
    return re.sub(r'\s+#.*$', '', v).strip()


def ascii_(s):
    return unicodedata.normalize('NFKD', s).encode('ascii', 'ignore').decode()


SPECIAL = {'F. Chung Graham': 'chung', 'Dean Chung': 'chung-dean', 'N. Graham': 'graham-n',
           '"Tom Odda" (pseudonym)': 'odda', 'G. W. Peck': 'peck'}


def author_key(name):
    name = strip_comment(name).strip().strip('"')
    if name in SPECIAL:
        return SPECIAL[name]
    toks = [t for t in ascii_(name).replace('.', '. ').split() if t not in ('Jr.', 'Jr')]
    if not toks:
        return None
    sur = toks[-1].lower()
    if sur == 'graham' and toks[0][0] in 'R':
        return 'GRAHAM'
    first = toks[0][0].lower()
    if sur in ('yao', 'li', 'cheng', 'chen', 'brown', 'zhou', 'zhu', 'wang', 'young', 'demaine', 'lin', 'savage', 'hales'):
        if sur == 'cheng':  # C.-K. Cheng vs E. Cheng / E. Y. Cheng
            return 'cheng-' + first
        if sur in ('demaine', 'hales', 'savage'):
            return sur
        return sur + '-' + first
    return sur


papers = read_notes('papers')
P = {}
for pid, (fm, body) in papers.items():
    try:
        year = int(fm.get('year', '0')[:4])
    except ValueError:
        year = int(re.search(r'(\d{4})', pid).group(1))
    auth = fm.get('authors', '').strip('[]')
    auth = strip_comment(auth)
    names = [a.strip() for a in re.split(r',(?![^()]*\))', auth) if a.strip()]
    keys = [author_key(n) for n in names]
    keys = [k for k in keys if k and k != 'GRAHAM']
    hubs = [h.strip() for h in strip_comment(fm.get('hubs', '')).strip('[]').split(',') if h.strip()]
    P[pid] = dict(year=year, co=sorted(set(keys)), kind=strip_comment(fm.get('kind', '')),
                  hubs=hubs, secs=sections(body), body=body, quality=strip_comment(fm.get('text_quality', '')))

dec = lambda y: f"{y // 10 * 10}s"
print('=' * 70)
print('1. PAPERS AND AUTHORSHIP')
print('paper notes:', len(P))
by_dec = defaultdict(list)
for p in P.values():
    by_dec[dec(p['year'])].append(p)
print('decade  n  solo%  mean#coauthors  survey/expository%')
for d in sorted(by_dec):
    ps = by_dec[d]
    solo = sum(1 for p in ps if not p['co'])
    surv = sum(1 for p in ps if any(k in p['kind'] for k in ('survey', 'expository', 'historical')))
    print(f"{d}  {len(ps):3d}  {100*solo/len(ps):5.1f}  {statistics.mean(len(p['co']) for p in ps):5.2f}  {100*surv/len(ps):5.1f}")

coc = Counter(k for p in P.values() for k in p['co'])
print('\nTop coauthors (paper notes):', ', '.join(f"{k} {v}" for k, v in coc.most_common(16)))
print('distinct coauthor keys:', len(coc), '; coauthors on exactly one paper:', sum(1 for v in coc.values() if v == 1))

# first appearance of new coauthors per decade
first_year = {}
for pid in sorted(P, key=lambda x: P[x]['year']):
    for k in P[pid]['co']:
        first_year.setdefault(k, P[pid]['year'])
print('new coauthors by decade:', dict(sorted(Counter(dec(y) for y in first_year.values()).items())))

# ---- questions ----
questions = read_notes('questions')


def year_of(pid):
    pid = pid.strip()
    if pid in P:
        return P[pid]['year']
    m = re.search(r'P-(\d{4})', pid)
    return int(m.group(1)) if m else None


print('\nCoauthor profiles: papers, mean year, top hubs, questions first-posed in their papers, errata bullets/paper')

ERR_SECS = lambda p: [v for k, v in p['secs'].items() if k.lower().startswith('errata') or k.lower().startswith('published errata')]


def errata_bullets(p):
    bl = []
    for s in ERR_SECS(p):
        for line in s.splitlines():
            if re.match(r'\s*[-*] ', line) or re.match(r'\s*\d+\. ', line):
                t = line.strip()
                if re.match(r'^[-*]\s*(none|no errata|nothing)', t, re.I):
                    continue
                bl.append(t)
    return bl


q_by_paper = Counter()
for qid, (fm, body) in questions.items():
    fs = strip_comment(fm.get('first_seen', '')).split()[0] if fm.get('first_seen') else ''
    q_by_paper[fs] += 1
for k, v in coc.most_common(12):
    ps = [p for p in P.values() if k in p['co']]
    pids = [pid for pid, p in P.items() if k in p['co']]
    hubc = Counter(h for p in ps for h in p['hubs'])
    nq = sum(q_by_paper[pid] for pid in pids)
    ne = sum(len(errata_bullets(p)) for p in ps)
    yrs = [p['year'] for p in ps]
    print(f"  {k:12s} n={v:2d} years {min(yrs)}-{max(yrs)} median {int(statistics.median(yrs))}  Q/paper {nq/v:4.2f}  err/paper {ne/v:4.2f}  hubs: " +
          '; '.join(f"{h.replace('H-','')} {c}" for h, c in hubc.most_common(3)))
print('  (same, excluding the 1980 Erdős–Graham problem monograph P-1980_11_number_theory)')
for k in ('erdos',):
    pids = [pid for pid, p in P.items() if k in p['co'] and pid != 'P-1980_11_number_theory']
    print(f"  {k:12s} n={len(pids)}  Q/paper {sum(q_by_paper[x] for x in pids)/len(pids):4.2f}  err/paper {sum(len(errata_bullets(P[x])) for x in pids)/len(pids):4.2f}")
solo = [pid for pid, p in P.items() if not p['co']]
print(f"  {'(solo)':12s} n={len(solo)}  Q/paper {sum(q_by_paper[x] for x in solo)/len(solo):4.2f}  err/paper {sum(len(errata_bullets(P[x])) for x in solo)/len(solo):4.2f}  hubs: " +
      '; '.join(f"{h.replace('H-','')} {c}" for h, c in Counter(h for x in solo for h in P[x]['hubs']).most_common(4)))

qn = defaultdict(lambda: [0, 0])
for pid, p in P.items():
    if pid == 'P-1980_11_number_theory':
        continue
    k = min(len(p['co']), 3)
    qn[k][0] += 1
    qn[k][1] += q_by_paper[pid]
print('questions per paper by number of coauthors (3 = 3+; excl. 1980_11):', {k: (v[0], round(v[1] / v[0], 2)) for k, v in sorted(qn.items())})
# Chung era share of hubs
print('\nHub distribution: share of papers with Chung, by hub (hubs with >=8 papers)')
hub_papers = defaultdict(list)
for pid, p in P.items():
    for h in p['hubs']:
        hub_papers[h].append(pid)
for h, ps in sorted(hub_papers.items(), key=lambda x: -len(x[1])):
    if len(ps) >= 8:
        ys = [P[x]['year'] for x in ps]
        print(f"  {h:50s} n={len(ps):3d} chung {sum('chung' in P[x]['co'] for x in ps):2d} erdos {sum('erdos' in P[x]['co'] for x in ps):2d} solo {sum(not P[x]['co'] for x in ps):2d}  median yr {int(statistics.median(ys))}")

print('=' * 70)
print('2. TECHNIQUES: spread across papers, years, hubs')
techs = read_notes('techniques')
rows = []
single = 0
for tid, (fm, body) in techs.items():
    sec = sections(body)
    app = sec.get('Appearances', '')
    pids = set(x for x in LINK.findall(app) if x.startswith('P-') and x in P)
    fs = strip_comment(fm.get('first_seen', '')).split()[0] if fm.get('first_seen') else ''
    if fs in P:
        pids.add(fs)
    if len(pids) <= 1:
        single += 1
    if not pids:
        continue
    ys = [P[x]['year'] for x in pids]
    hubs = set(h for x in pids for h in P[x]['hubs'])
    rows.append((tid, len(pids), min(ys), max(ys), max(ys) - min(ys), len(hubs)))
print('technique notes:', len(techs), '; appearing in <=1 paper:', single)
spans = [r[4] for r in rows]
print('techniques with span >= 20 yrs:', sum(s >= 20 for s in spans), '; >= 40 yrs:', sum(s >= 40 for s in spans))
print('papers per technique: median', statistics.median(r[1] for r in rows), 'max', max(r[1] for r in rows))
print('Top 25 by (#hubs, span):')
for r in sorted(rows, key=lambda r: (-r[5], -r[4]))[:25]:
    print(f"  {r[0]:62s} papers {r[1]:2d}  {r[2]}-{r[3]} ({r[4]:2d}y)  hubs {r[5]}")
print('Top 12 by span:')
for r in sorted(rows, key=lambda r: (-r[4], -r[5]))[:12]:
    print(f"  {r[0]:62s} papers {r[1]:2d}  {r[2]}-{r[3]} ({r[4]:2d}y)  hubs {r[5]}")
# how many papers use at least one of the top-20 multi-hub techniques
top = [r[0] for r in sorted(rows, key=lambda r: (-r[5], -r[4], -r[1]))[:20]]
cover = set()
for tid in top:
    sec = sections(techs[tid][1])
    cover |= set(x for x in LINK.findall(sec.get('Appearances', '')) if x in P)
print(f'papers touched by the 20 most widely spread techniques (Appearances): {len(cover)} of {len(P)}')
# also papers whose "Uses" section links any T-
uses_T = sum(1 for p in P.values() if 'T-' in p['secs'].get('Uses', ''))
print('papers whose Uses section names at least one T- note:', uses_T)
tcount = Counter()
for p in P.values():
    for t in set(x for x in LINK.findall(p['secs'].get('Uses', '') + p['secs'].get('Contributes', '')) if x.startswith('T-')):
        tcount[t] += 1
print('most linked techniques from paper Uses/Contributes:', ', '.join(f"{t[2:]} {c}" for t, c in tcount.most_common(12)))

print('=' * 70)
print('3. QUESTIONS')
Q = {}
for qid, (fm, body) in questions.items():
    fs = strip_comment(fm.get('first_seen', '')).split()[0] if fm.get('first_seen') else ''
    st = fm.get('status', '').strip()
    Q[qid] = dict(fs=fs, year=year_of(fs) if fs else None, status=st, body=body)
print('question notes:', len(Q))
dq = Counter(dec(q['year']) for q in Q.values() if q['year'])
print('by first_seen decade:', dict(sorted(dq.items())))
dq2 = Counter(dec(q['year']) for q in Q.values() if q['year'] and q['fs'] != 'P-1980_11_number_theory')
print('by first_seen decade excluding P-1980_11_number_theory, and per paper of that decade:',
      {d: (dq2[d], round(dq2[d] / len(by_dec[d]), 2)) for d in sorted(dq2)})
qp = Counter(q['fs'] for q in Q.values())
print('papers posing the most questions:', ', '.join(f"{k} {v}" for k, v in qp.most_common(10)))
kinds_q = Counter()
for q in Q.values():
    k = P[q['fs']]['kind'] if q['fs'] in P else '?'
    kinds_q['survey/expository/problem' if any(s in k for s in ('survey', 'expos', 'problem', 'histor')) else k] += 1
print('questions by kind of first_seen paper:', dict(kinds_q))
nposing = sum(1 for pid in P if qp[pid] > 0)
print('papers that pose >=1 question:', nposing, 'of', len(P))


def status_class(st):
    s = st.lower()
    if s.startswith('open'):
        return 'open'
    if 'reader' in s:
        return 'reader'
    if s.startswith('solved-externally') or s.startswith('partially:external'):
        return 'external'
    if s.startswith('partially') or s.startswith('partially-answered'):
        return 'partial-in-corpus'
    if s.startswith('solved'):
        return 'solved-in-corpus'
    return 'other'


sc = Counter(status_class(q['status']) for q in Q.values())
print('status classes:', dict(sc))
gaps, same = [], 0
selfsolved = []
for qid, q in Q.items():
    m = re.search(r'(?:solved-by|solved|solved-in-corpus|partially):(P-[\w-]+)', q['status'])
    if m and m.group(1) in P and q['year']:
        g = P[m.group(1)]['year'] - q['year']
        gaps.append(g)
        selfsolved.append((qid, q['fs'], m.group(1), g))
        if m.group(1) == q['fs']:
            same += 1
print('in-corpus (solved or partially) with named paper:', len(gaps), ' same paper:', same,
      ' gap median', statistics.median(gaps) if gaps else None, ' max', max(gaps) if gaps else None)
print('  gaps:', sorted(gaps))
# answered in corpus via incoming answers links
ans_in = 0
for qid, q in Q.items():
    inc = sections(q['body']).get('Incoming links', '')
    if re.search(r'`(answers|partially-answers)` ←', inc):
        ans_in += 1
print('questions with an incoming answers/partially-answers link:', ans_in)

# keyword typology of question statements (heuristic)
TYPES = [
    ('limit-exists', r'does the limit|limit exist|lim\b.*exist|exists? the limit'),
    ('exact-value/determine', r'determine|exact value|what is the (?:value|least|largest|smallest|maximum|minimum|true)|find the|compute|evaluate|true value|precise value|is it equal|= ?\?'),
    ('asymptotic/order', r'asymptotic|order of magnitude|grows?\b|growth|\bo\(|\\sim|tends? to|\\to\s*\\infty|rate of'),
    ('bounds (improve/upper/lower)', r'improve|upper bound|lower bound|better bound|sharpen'),
    ('existence/is-it-true', r'is it true|does there exist|are there|is there|exist[s]? (?:a|an|infinitely)|must there'),
    ('characterise/classify', r'characteri[sz]|classify|which (?:graphs|sets|n|integers|values|codes|trees)|for which'),
    ('algorithm/complexity', r'algorithm|np-|polynomial[- ]time|complexity|efficient'),
    ('conjecture', r'conjecture'),
    ('prize', r'\\\$\d|prize|reward'),
]
tc = Counter()
for q in Q.values():
    stmt = q['body'].split('**Context.**')[0].lower()
    for name, rx in TYPES:
        if re.search(rx, stmt):
            tc[name] += 1
print('question statement keyword types (non-exclusive):', dict(tc))
# limit-exists type list
print('question types by coauthor of the posing paper (share of that group\'s questions; excl. 1980_11):')
for k in ('erdos', 'chung', 'diaconis', 'butler', 'rothschild', 'garey', None):
    qs = [q for q in Q.values() if q['fs'] in P and q['fs'] != 'P-1980_11_number_theory' and ((k is None and not P[q['fs']]['co']) or (k and k in P[q['fs']]['co']))]
    if not qs:
        continue
    c = Counter()
    for q in qs:
        stmt = q['body'].split('**Context.**')[0].lower()
        for name, rx in TYPES:
            if re.search(rx, stmt):
                c[name] += 1
    print(f"  {k or 'solo':10s} nQ={len(qs):3d} " + ' '.join(f"{n.split('/')[0]}={100*c[n]/len(qs):.0f}%" for n, _ in TYPES if n not in ('limit-exists', 'prize')) +
          f"  open={100*sum(status_class(q['status'])=='open' for q in qs)/len(qs):.0f}%")
lim = [qid for qid, q in Q.items() if re.search(TYPES[0][1], q['body'].split('**Context.**')[0].lower())]
print('  limit-exists ids:', lim[:12])
conj_ids = [qid for qid in Q if 'conjecture' in qid]
print('question ids containing "conjecture":', len(conj_ids), ' status:', dict(Counter(status_class(Q[x]['status']) for x in conj_ids)))
# whose conjecture? names in id before 'conjecture'
who = Counter()
for x in conj_ids:
    pre = x[2:].split('-conjecture')[0]
    who[pre.split('-')[0] if pre else '?'] += 1
print('  first token of conjecture ids:', dict(who.most_common(15)))
ext_neg = [qid for qid, q in Q.items() if status_class(q['status']) == 'external' and re.search(r'neg|false|\bno\b', q['status'].lower())]
print('external solutions that are negative:', len(ext_neg), 'of', sc['external'])


# answering notes (R- or P-) -> year, via Incoming links
res_all = read_notes('results')
def note_year(nid):
    if nid in P:
        return P[nid]['year']
    if nid in res_all:
        fs = strip_comment(res_all[nid][0].get('first_seen', '')).split()
        return P[fs[0]]['year'] if fs and fs[0] in P else None
    return None
agaps = []
for qid, q in Q.items():
    inc = sections(q['body']).get('Incoming links', '')
    ys = []
    for line in inc.splitlines():
        if re.search(r'`(answers|partially-answers)` ←', line):
            for nid in LINK.findall(line.split('—')[0]):
                y = note_year(nid)
                if y is not None:
                    ys.append(y)
    if ys and q['year']:
        agaps.append(min(ys) - q['year'])
print('questions with dated in-corpus answers/partial answers:', len(agaps), '; same year or earlier:', sum(g <= 0 for g in agaps),
      '; 1-5 yrs:', sum(1 <= g <= 5 for g in agaps), '; 6-15:', sum(6 <= g <= 15 for g in agaps), '; >15:', sum(g > 15 for g in agaps))
# Graham's own guesses
OWN = r'we conjecture|we believe|we expect|it seems likely|we suspect|we would guess|we guess|it is tempting|seems plausible|graham conjecture|graham[^.]{0,40}conjectur|our conjecture|it appears that|we feel'
own = [qid for qid, q in Q.items() if re.search(OWN, q['body'].split('## Appearances')[0].lower())]
print('questions whose statement/context carries an own-guess phrase (we conjecture/believe/expect/...):', len(own))
print('  their status classes:', dict(Counter(status_class(Q[x]['status']) for x in own)))
for x in own:
    if status_class(Q[x]['status']) not in ('open',):
        print('    ', x, '|', Q[x]['status'][:110])
others = [qid for qid, q in Q.items() if re.search(r'^\*\*statement\.\*\*\s*\((?:erd|burr|simonovits|sós|sos|rado|ulam|newman|selfridge|straus|chvátal|frankl|lovász|szemer)', q['body'].lower())]
print('questions whose statement opens by attributing to another person (heuristic):', len(others))
print('=' * 70)
print('4. UNCITED PRECEDENT P->P (paper notes, both arrow directions; unique pairs later<-earlier)')
pairs = {}
for pid, p in P.items():
    for line in p['body'].splitlines():
        if 'uncited-precedent' not in line:
            continue
        # the first link after the type
        m = re.search(r'uncited-precedent`?\s*(→|←|->|<-)?\s*\[\[(P-[^\]|]+)', line)
        if not m:
            m2 = re.search(r'\[\[(P-[^\]|]+)\]\][^\n]*uncited-precedent', line)
            if not m2:
                continue
            tgt = m2.group(1)
        else:
            tgt = m.group(2)
        if tgt not in P or tgt == pid:
            continue
        a, b = (pid, tgt) if (P[pid]['year'], pid) > (P[tgt]['year'], tgt) else (tgt, pid)
        pairs[(a, b)] = line
print('unique (later, earlier) pairs:', len(pairs))
G = []
for (a, b) in pairs:
    g = P[a]['year'] - P[b]['year']
    sa, sb = set(P[a]['co']), set(P[b]['co'])
    shared = bool(sa & sb) or (not sa and not sb)
    G.append(dict(later=a, earlier=b, gap=g, shared_coauthor=bool(sa & sb), later_new_coauthors=bool(sa - sb),
                  hub_overlap=bool(set(P[a]['hubs']) & set(P[b]['hubs'])), earlier_solo=not sb, later_solo=not sa,
                  later_chung='chung' in sa, later_kind=P[a]['kind'], earlier_kind=P[b]['kind']))
gs = sorted(x['gap'] for x in G)
print('gaps: median', statistics.median(gs), 'mean %.1f' % statistics.mean(gs), 'max', max(gs), ' zero-gap', gs.count(0))
print('  gap histogram:', dict(sorted(Counter(min(g // 5 * 5, 30) for g in gs).items())), '(bins of 5 yrs; 30 = 30+)')
for key in ('shared_coauthor', 'later_new_coauthors', 'hub_overlap', 'earlier_solo', 'later_solo', 'later_chung'):
    print(f'  {key}: {sum(x[key] for x in G)} / {len(G)}')
print('  later decade:', dict(sorted(Counter(dec(P[x["later"]]["year"]) for x in G).items())))
print('  earlier decade:', dict(sorted(Counter(dec(P[x["earlier"]]["year"]) for x in G).items())))
hp = Counter()
for x in G:
    hl = P[x['later']]['hubs'][:1] or ['?']
    he = P[x['earlier']]['hubs'][:1] or ['?']
    hp[(he[0].replace('H-', ''), hl[0].replace('H-', ''))] += 1
# controls: (a) pairs Graham DID cite ("Cites own earlier work"), (b) all ordered pairs of papers
cited = set()
for pid, p in P.items():
    for t in set(LINK.findall(p['secs'].get('Cites own earlier work', ''))):
        if t in P and P[t]['year'] <= p['year'] and t != pid:
            cited.add((pid, t))
def pair_stats(pairs_):
    n = len(pairs_)
    sh = sum(bool(set(P[a]['co']) & set(P[b]['co'])) for a, b in pairs_)
    ho = sum(bool(set(P[a]['hubs']) & set(P[b]['hubs'])) for a, b in pairs_)
    es = sum(not P[b]['co'] for a, b in pairs_)
    e60 = sum(P[b]['year'] < 1970 for a, b in pairs_)
    gp = statistics.median(P[a]['year'] - P[b]['year'] for a, b in pairs_)
    return f"n={n}  shared coauthor {100*sh/n:.0f}%  hub overlap {100*ho/n:.0f}%  earlier solo {100*es/n:.0f}%  earlier in 1960s {100*e60/n:.0f}%  median gap {gp}"
print('  CONTROL uncited pairs :', pair_stats(list(pairs)))
print('  CONTROL cited pairs   :', pair_stats(list(cited)))
allpairs = [(a, b) for a in P for b in P if P[b]['year'] < P[a]['year']]
print('  CONTROL all pairs     :', pair_stats(allpairs))
print('  later-paper kinds:', dict(Counter(P[x['later']]['kind'] for x in G)))
print('  (earlier primary hub -> later primary hub):')
for (e, l), c in hp.most_common(40):
    print(f'     {c}  {e} -> {l}')
print('  most-forgotten earlier papers:', Counter(x['earlier'] for x in G).most_common(8))
print('  most-forgetting later papers:', Counter(x['later'] for x in G).most_common(6))
print('  pairs with gap >= 15:')
for x in sorted(G, key=lambda x: -x['gap']):
    if x['gap'] >= 15:
        print(f"     {x['gap']:2d}  {x['later']} <- {x['earlier']}  later co={P[x['later']]['co']} earlier co={P[x['earlier']]['co']}")
# all uncited-precedent links (any note kinds) whose two ends are both anchored to years
allp = 0
for folder in ('papers', 'results', 'techniques', 'objects', 'questions'):
    for nid, (fm, body) in read_notes(folder).items():
        allp += len(re.findall(r'uncited-precedent', body))
print('all uncited-precedent mentions across P/R/T/O/Q notes:', allp)
# denominator: how often papers DO cite own earlier work
cites = [len(set(x for x in LINK.findall(p['secs'].get('Cites own earlier work', '')) if x.startswith('P-'))) for p in P.values()]
print('mean # own earlier papers cited per paper (as recorded):', round(statistics.mean(cites), 2), '; papers citing none:', sum(c == 0 for c in cites))

print('=' * 70)
print('5. ERRATA (bullets under "## Errata found by reading" and variants)')
cats = [  # priority: most severe first
    ('false statement/counterexample', r'counterexample|is false|are false|false for|fails|not true|refut|does not hold|wrong theorem|is wrong'),
    ('missing case/hypothesis/proof gap', r'missing|omit|case|assum|hypothes|\bgap\b|incomplete|does not follow|needs|silently|only when|not justified|unproved'),
    ('overstatement/priority/attribution of result', r'overstat|first to|priority|best possible|sharp|"only|already (?:in|known|proved)|due to|is (?:djokovi|erd)'),
    ('table/listed value/figure', r'table|row|column|figure|fig\.|list(?:ed)?\b|entry|entries'),
    ('arithmetic/numeric/closed form', r'arithmetic|sum\b|closed form|miscount|count|off by|factor|\bis \*\*|value|\d+, not|, not \$?\d|should be|equals|=\s*\d'),
    ('reference/citation/name/date', r'reference|\bref\.|cited|cites|credited|attribut|\[\w*\d+\w*\]|dated|spell|acknowledg|\bname|year|journal|volume'),
    ('formula/index/symbol typo', r'read \$|read "|typo|index|subscript|sign|exponent|misprint|printed|for \$|\$'),
]
ecat = Counter()
n_err_papers, n_b = 0, 0
per_dec = defaultdict(lambda: [0, 0])
per_nco = defaultdict(lambda: [0, 0])
per_q = defaultdict(lambda: [0, 0])
known = 0
for pid, p in P.items():
    bl = errata_bullets(p)
    secs_txt = ' '.join(ERR_SECS(p)).lower()
    d = dec(p['year'])
    per_dec[d][0] += 1
    per_dec[d][1] += len(bl)
    nc = min(len(p['co']), 3)
    per_nco[nc][0] += 1
    per_nco[nc][1] += len(bl)
    qk = 'ocr' if 'ocr' in (p['quality'] or '').lower() else 'text'
    per_q[qk][0] += 1
    per_q[qk][1] += len(bl)
    if bl:
        n_err_papers += 1
        n_b += len(bl)
    for b in bl:
        lb = re.sub(r'\[reader[^\]]*\]|\(may be known\)', '', b.lower())
        first = None
        for name, rx in cats:
            if re.search(rx, lb):
                first = name
                break
        ecat[first or 'unclassified'] += 1
print('papers with >=1 erratum bullet:', n_err_papers, 'of', len(P), '; bullets:', n_b)
print('first-match category (priority order as listed):', dict(ecat.most_common()))
print('errata bullets per paper by decade:', {d: round(v[1] / v[0], 2) for d, v in sorted(per_dec.items())})
print('errata bullets per paper by #coauthors (3 = 3+):', {k: (v[0], round(v[1] / v[0], 2)) for k, v in sorted(per_nco.items())})
print('errata bullets per paper by text_quality:', {k: (v[0], round(v[1] / v[0], 2)) for k, v in sorted(per_q.items())})
# mathematically substantive errata: keyword 'false', 'counterexample', 'fails', 'missing case', 'gap'
subst = []
for pid, p in P.items():
    for b in errata_bullets(p):
        if re.search(r'counterexample|is false|fails|not true|incomplete|missing case|case missing|does not follow|refut', b.lower()):
            subst.append(pid)
print('bullets with substantive keywords (false/counterexample/fails/incomplete/missing case):', len(subst), 'in', len(set(subst)), 'papers')
print('  by decade:', dict(sorted(Counter(dec(P[x]['year']) for x in set(subst)).items())))
SUBST = r'counterexample|is false|are false|false for|fails|not true|refut|does not hold|incomplete|missing case|case missing|does not follow'
SMALL = r'(?:n|k|r|s|t|m|a|b)\s*=\s*[0-9]\b|for small|small \$?n|n\\le ?\d|at \$k=0|for \$t=1|for \$r=|odd \$n|K_\d|K_n\$, \$n\\ge4|C_\d|P_4|triangle|=3\$|=2\$|=1\$'
sub = [b for p in P.values() for b in errata_bullets(p) if re.search(SUBST, b.lower())]
print('substantive bullets (broader regex):', len(sub), '; of which name an explicit small parameter value or small graph:', sum(bool(re.search(SMALL, b)) for b in sub))
d2 = defaultdict(lambda: [0, 0])
for pid, p in P.items():
    if pid == 'P-1980_11_number_theory':
        continue
    d2[dec(p['year'])][0] += 1
    d2[dec(p['year'])][1] += len(errata_bullets(p))
print('errata bullets per paper by decade, excluding P-1980_11_number_theory (31 bullets):', {k: round(v[1] / v[0], 2) for k, v in sorted(d2.items())})
for kind in ('research', 'survey'):
    ps = [p for p in P.values() if p['kind'].startswith(kind)]
    print(f'errata bullets per paper, kind={kind}: n={len(ps)}  {sum(len(errata_bullets(p)) for p in ps)/len(ps):.2f}')
comp_err = sum(1 for p in P.values() for b in errata_bullets(p) if re.search(r'table|computer|computed|computation', re.sub(r'\[reader[^\]]*\]', '', b.lower())))
print('bullets mentioning table/computer/computation:', comp_err)

print('=' * 70)
print('6. COMPUTATION AND EXPLICIT CONSTANTS (in Graham\'s papers, not readers\' checks)')
comp_rx = re.compile(r'(?<!reader-)(computer|computation|computed|exhaustive search|machine search|by machine|simulation|numerical(?:ly)?)', re.I)
cd = defaultdict(lambda: [0, 0])
for pid, p in P.items():
    txt = p['secs'].get('Précis', '') + p['secs'].get('Precis', '')
    txt = re.sub(r'\[reader[^\]]*\]', '', txt)
    d = dec(p['year'])
    cd[d][0] += 1
    if comp_rx.search(txt):
        cd[d][1] += 1
print('papers whose Précis mentions computer/computation/simulation, by decade:', {d: f"{v[1]}/{v[0]}" for d, v in sorted(cd.items())})
fr = defaultdict(lambda: [0, 0])
for pid, p in P.items():
    f = p['secs'].get('Fingerprints', '')
    d = dec(p['year'])
    fr[d][0] += 1
    if re.search(r'\\frac\{?\d+\}?\{?\d+|\b\d+/\d+\b|\d\.\d{3,}', f):
        fr[d][1] += 1
print('papers whose Fingerprints hold an explicit fraction or 3+-digit decimal, by decade:', {d: f"{v[1]}/{v[0]}" for d, v in sorted(fr.items())})
objs = read_notes('objects')
const_objs = [o for o in objs if re.search(r'constant|ratio|number', o)]
print('object notes:', len(objs), '; with constant/ratio/number in id:', len(const_objs))
res = read_notes('results')
best = sum(1 for r, (fm, b) in res.items() if re.search(r'best possible|sharp|tight', b.split('## Appearances')[0], re.I))
print('result notes:', len(res), '; stating best possible/sharp/tight:', best)

print('=' * 70)
print('7. MIGRATION BETWEEN APPLIED AND PURE HUBS')
APPLIED = {'H-bell-labs-applied-origins', 'H-scheduling-and-worst-case-analysis', 'H-combinatorial-algorithms',
           'H-coding-theory', 'H-graph-distance-matrices-and-addressing'}
PURE = {'H-ramsey-theory', 'H-erdos-conjectures', 'H-complete-sequences', 'H-egyptian-fractions', 'H-covering-the-integers',
        'H-distribution-modulo-one', 'H-power-residues-and-characters', 'H-partitions', 'H-polynomials-over-the-integers',
        'H-fibonacci-and-linear-recurrences', 'H-semigroups', 'H-logic-and-finite-algebras'}


def pclass(pid):
    hs = set(P[pid]['hubs']) if pid in P else set()
    a, b = bool(hs & APPLIED), bool(hs & PURE)
    return 'both' if a and b else 'applied' if a else 'pure' if b else 'other'


print('paper class by decade (applied / pure / both / other):')
cl = defaultdict(Counter)
for pid, p in P.items():
    cl[dec(p['year'])][pclass(pid)] += 1
for d in sorted(cl):
    print(f"  {d}: " + ', '.join(f"{k} {cl[d][k]}" for k in ('applied', 'pure', 'both', 'other')))
bl = [pid for pid, p in P.items() if 'H-bell-labs-applied-origins' in p['hubs']]
print('Bell-Labs-hub papers:', len(bl), '; also in a pure hub:', sum(bool(set(P[x]['hubs']) & PURE) for x in bl),
      '; other hubs they sit in:', Counter(h for x in bl for h in P[x]['hubs'] if h != 'H-bell-labs-applied-origins').most_common(8))

# typed links between notes anchored to applied vs pure papers
anchor = {}
for folder in ('results', 'techniques', 'questions', 'objects'):
    for nid, (fm, body) in read_notes(folder).items():
        fs = strip_comment(fm.get('first_seen', '')).split()
        if fs and fs[0] in P:
            anchor[nid] = fs[0]
for pid in P:
    anchor[pid] = pid
alln = {}
for folder in ('papers', 'results', 'techniques', 'questions', 'objects'):
    alln.update(read_notes(folder))
mig = Counter()
chron = Counter()
for nid, (fm, body) in alln.items():
    if nid not in anchor:
        continue
    for line in body.splitlines():
        m = re.match(r'\s*-\s*`([a-z?-]+)`\s*(→|->)\s*\[\[([A-Z]-[^\]|]+)', line)
        if not m:
            continue
        typ, tgt = m.group(1), m.group(3)
        if typ not in ('could-apply-to', 'same-object?', 'uncited-precedent', 'answers', 'partially-answers', 'generalizes', 'analogous-to', 'uses'):
            continue
        if tgt not in anchor:
            continue
        a, b = pclass(anchor[nid]), pclass(anchor[tgt])
        if {a, b} == {'applied', 'pure'}:
            mig[(typ, f'{a}->{b}')] += 1
            ya, yb = P[anchor[nid]]['year'], P[anchor[tgt]]['year']
            src_first = 'applied-earlier' if (a == 'applied') == (ya <= yb) else 'pure-earlier'
            chron[(typ, src_first)] += 1
print('typed links crossing applied<->pure (by direction of the link):')
for k, v in sorted(mig.items()):
    print('  ', k, v)
print('same links by which side is chronologically earlier:')
for k, v in sorted(chron.items()):
    print('  ', k, v)

print('=' * 70)
print('8. TECHNIQUE-TO-TECHNIQUE LINK GRAPH (any typed link between two T- notes)')
adj = defaultdict(set)
ttypes = Counter()
for tid, (fm, body) in techs.items():
    for line in body.splitlines():
        m = re.match(r'\s*-\s*`([a-z?-]+)`\s*(→|->|←|<-)\s*(.*)', line)
        if not m:
            continue
        for t2 in LINK.findall(m.group(3).split(' — ')[0]):
            if t2.startswith('T-') and t2 != tid and t2 in techs:
                adj[tid].add(t2); adj[t2].add(tid); ttypes[m.group(1)] += 1
seen, comps = set(), []
for t in techs:
    if t in seen or t not in adj:
        continue
    stack, comp = [t], set()
    while stack:
        x = stack.pop()
        if x in comp:
            continue
        comp.add(x); stack.extend(adj[x] - comp)
    seen |= comp; comps.append(comp)
comps.sort(key=len, reverse=True)
print('techniques with a T-T link:', len(adj), 'of', len(techs), '; components:', [len(c) for c in comps][:8], '; link types:', dict(ttypes))
deg = sorted(adj, key=lambda t: -len(adj[t]))[:12]
print('most connected techniques:', ', '.join(f"{t[2:]} {len(adj[t])}" for t in deg))
