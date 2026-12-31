#!/usr/bin/env python3
"""Build the website "Reading Ron Graham" into tools/rongraham/site/ (git-ignored).

    python3 tools/rongraham/build/build.py

The code and the look (build/, src/, vendor/) live in the website repo, in tools/rongraham/.
The content stays with the project at $RON_GRAHAM (default ~/devel/ron-graham): brain/,
site/content/new-results.md and the archive PDFs. tools/deploy.sh rongraham copies the
output to rongraham/. Below, "dist/" means the output folder.

Needs only the Python standard library and the `pandoc` binary.
1. runs site/build/export.py (brain/ -> dist/data/graph.json);
2. renders every Markdown file of brain/ that the site shows with pandoc, batched and in parallel;
3. writes every page except the timeline (writings, papers, zk, method, code, about);
4. copies src/css, src/js, src/timeline and vendor/ into dist/. dist/index.html is
   src/timeline/index.html copied verbatim, or a placeholder while that file does not exist.
Never reads sources/ or brain/corpus/text/.
"""
import ast, collections, concurrent.futures as cf, html, json, os, re, shutil, subprocess, sys, time, unicodedata

T0 = time.time()
BUILD = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.dirname(BUILD)                       # tools/rongraham in the website repo: code and look
ROOT = os.environ.get('RON_GRAHAM', os.path.expanduser('~/devel/ron-graham'))   # the project: content
BRAIN = os.path.join(ROOT, 'brain')
ZK = os.path.join(BRAIN, 'zk')
CONTENT = os.path.join(ROOT, 'site', 'content')
SRC = os.path.join(TOOL, 'src')
DIST = os.path.join(TOOL, 'site')                   # git-ignored; tools/deploy.sh copies it to rongraham/
VENDOR = os.path.join(TOOL, 'vendor')
PANDOC = shutil.which('pandoc') or '/opt/homebrew/bin/pandoc'
WORKERS = os.cpu_count() or 4
STATS = collections.Counter()
UNRESOLVED = collections.Counter()


def log(*a):
    print(f'[{time.time() - T0:5.1f}s]', *a, flush=True)


def esc(s):
    return html.escape(str(s), quote=False)


def attr(s):
    return html.escape(str(s), quote=True)


def read(p):
    with open(p, encoding='utf-8') as f:
        return f.read()


def write(rel, text):
    p = os.path.join(DIST, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(text)
    STATS['files written'] += 1


# ---------------------------------------------------------------- sanitising
_PATH_RULES = [
    (re.compile(r'(?:/private)?/(?:var/folders|tmp)/[^\s`"\'<>()\]]*?/scratchpad/'), 'scratchpad/'),
    (re.compile(r'/(?:Users|home)/[^/\s`"\'<>]+/(?:[^/\s`"\'<>]+/)*?ron-graham/'), ''),
    (re.compile(r'/(?:Users|home)/[^/\s`"\'<>]+/(?:[^/\s`"\'<>]+/)*?ron-graham\b'), '.'),
    (re.compile(r'/(?:Users|home)/[^/\s`"\'<>]+'), '~'),
    (re.compile(r'(?:/private)?/(?:var/folders|tmp)/[^\s`"\'<>()\]]*'), 'tmp/…'),
]


def sanitize(s):
    for rx, rep in _PATH_RULES:
        s, n = rx.subn(rep, s)
        STATS['absolute paths removed'] += n
    return s


# ---------------------------------------------------------------- small helpers
def slug(text):
    t = unicodedata.normalize('NFKD', text).encode('ascii', 'ignore').decode().lower()
    return re.sub(r'[^a-z0-9]+', '-', t).strip('-')[:60]


def strip_tags(h):
    return re.sub(r'<[^>]+>', '', h)


def humanize(nid):
    t = nid.split('-', 1)[1] if '-' in nid else nid
    t = t.replace('-', ' ').strip()
    return t[:1].upper() + t[1:]


def short_of(pid):
    """P-1978_03_scheduling -> 1978_03; P-1964-TM_transpositions -> 1964-TM."""
    m = re.match(r'P-(\d{4}_\d{2}[a-z]?)', pid)
    if m:
        return m.group(1)
    m = re.match(r'P-(\d{4})-([A-Za-z]+)_(\w+)', pid)
    return f'{m.group(1)}-{m.group(2)}' if m else pid[2:]


def inline_md(s):
    """Tiny Markdown subset for table cells: escape, **bold**, `code`."""
    s = esc(s)
    s = re.sub(r'`([^`]+)`', r'<code>\1</code>', s)
    s = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>', s)
    return s


# ---------------------------------------------------------------- frontmatter
FM_RE = re.compile(r'\A---\n(.*?)\n---[ \t]*\n?', re.S)


def parse_front(text):
    """Returns (ordered list of (key, value, comment), body). value is str or list."""
    m = FM_RE.match(text)
    if not m:
        return [], text
    raw = []
    for line in m.group(1).split('\n'):
        if not line.strip():
            continue
        if line[0] in ' \t-' or ':' not in line:
            if raw:
                raw[-1][1] += ' ' + line.strip()
            continue
        k, v = line.split(':', 1)
        raw.append([k.strip(), v.strip()])
    items = []
    for k, v in raw:
        comment = ''
        mm = re.search(r'\s#\s|\s#$', v)
        if mm and not v.startswith(('"', "'")):
            v, comment = v[:mm.start()].strip(), v[mm.end():].strip()
        if v.startswith('[') and v.endswith(']'):
            val = [x.strip().strip('"\'') for x in re.findall(r'"[^"]*"|\'[^\']*\'|[^,]+', v[1:-1]) if x.strip()]
        else:
            val = v.strip().strip('"\'')
        items.append((k, val, comment))
    return items, text[m.end():]


# ---------------------------------------------------------------- pandoc
PANDOC_BASE = [PANDOC, '-f', 'markdown-auto_identifiers-yaml_metadata_block+lists_without_preceding_blankline', '-t', 'html5', '--katex', '--wrap=none']
SPLIT = 'QZSPLITQZ'


def pandoc(md, extra=()):
    r = subprocess.run(PANDOC_BASE + list(extra), input=md.encode('utf-8'), capture_output=True)
    STATS['pandoc calls'] += 1
    if r.returncode:
        raise RuntimeError('pandoc failed: ' + r.stderr.decode()[:500])
    return r.stdout.decode('utf-8')


def render_many(docs, extra=(), chunk=40):
    """docs: list of (key, markdown). Renders in batches separated by marker paragraphs, in parallel."""
    chunks = [docs[i:i + chunk] for i in range(0, len(docs), chunk)]

    def work(ch):
        md = ''.join(f'\n\n{SPLIT}{i:05d}\n\n{m}\n\n' for i, (_, m) in enumerate(ch))
        out = pandoc(md, extra)
        parts = re.split(r'<p>' + SPLIT + r'(\d{5})</p>', out)
        if len(parts) != 2 * len(ch) + 1 or [int(x) for x in parts[1::2]] != list(range(len(ch))):
            STATS['pandoc fallback chunks'] += 1
            return {k: pandoc(m, extra) for k, m in ch}
        return {ch[i][0]: parts[2 + 2 * i].strip() for i in range(len(ch))}

    res = {}
    with cf.ThreadPoolExecutor(WORKERS) as ex:
        for d in ex.map(work, chunks):
            res.update(d)
    return res


# ---------------------------------------------------------------- registry of every linkable thing
REG = {}        # id -> {url, title, type}
PATHMAP = {}    # repo path (relative to brain/) -> url
CODE = {}       # script basename -> url
LEDGER = {}     # n -> row
SHORT = {}      # short paper id -> P- id
BACK = collections.defaultdict(set)       # note id -> set of zk note ids that link to it
MENTION = collections.defaultdict(dict)   # note id -> {url: label} for writings / method docs
TYPE_NAMES = {'P': 'Paper', 'R': 'Result', 'T': 'Technique', 'Q': 'Question', 'O': 'Object', 'H': 'Hub', 'A': 'Person'}
FOLDERS = [('papers', 'P', 'Papers'), ('hubs', 'H', 'Hubs'), ('results', 'R', 'Results'), ('techniques', 'T', 'Techniques'),
           ('questions', 'Q', 'Questions'), ('objects', 'O', 'Objects'), ('people', 'A', 'People')]
TYPE_PAGE = {'R': 'results', 'T': 'techniques', 'Q': 'questions', 'O': 'objects', 'A': 'people', 'H': 'index', 'P': None}

# ---------------------------------------------------------------- wikilinks
CODE_RE = re.compile(r'(?ms)^(?P<f>`{3,}|~{3,})[^\n]*\n.*?^(?P=f)[ \t]*$|(?P<b>`+)(?!`)[^\n]+?(?<!`)(?P=b)(?!`)')
WL_RE = re.compile(r'\[\[([^\[\]\n]+?)\]\]')


def md_escape(s):
    return re.sub(r'([\\`*_\[\]$<>#|~^])', r'\\\1', s)


def outside_code(md, fn):
    out, pos = [], 0
    for m in CODE_RE.finditer(md):
        out.append(fn(md[pos:m.start()]))
        out.append(m.group(0))
        pos = m.end()
    out.append(fn(md[pos:]))
    return ''.join(out)


def wikilinks(md, src=None, depth=1):
    root = '../' * depth

    def rep(m):
        inner, label = m.group(1), None
        if '|' in inner:
            inner, label = inner.split('|', 1)
        target, _, anchor = inner.partition('#')
        target = target.strip()
        info = REG.get(target)
        if not info:
            STATS['wikilinks unresolved'] += 1
            UNRESOLVED[target] += 1
            return f'<span class="wl-missing" title="unresolved link">{md_escape(label or inner)}</span>'
        STATS['wikilinks resolved'] += 1
        if src and src != target:
            BACK[target].add(src)
        href = root + info['url'] + ('#' + slug(anchor) if anchor else '')
        text = label if label else md_escape(target)
        return f'<a class="wl wl-{target[0]}" href="{href}" title="{attr(info["title"])}">{text}</a>'
    return outside_code(md, lambda s: WL_RE.sub(rep, s))


# ---------------------------------------------------------------- linking ids in rendered HTML
TAG_SPLIT = re.compile(r'(<!--.*?-->|<[^>]*>)', re.S)
SKIP_TAGS = {'a', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'pre', 'script', 'style', 'title', 'svg', 'button', 'select', 'textarea'}
REF_RE = None  # compiled after the registry is known


def compile_ref_re(odd_shorts):
    global REF_RE
    odd = '|'.join(re.escape(s) for s in sorted(odd_shorts, key=len, reverse=True)) or 'QZNEVERQZ'
    REF_RE = re.compile(r'''
        (?P<mdpath>(?<![\w/.-])(?:brain/)?(?:zk|writing|tools)/[\w./-]+?\.md(?![\w]))
      | (?P<report>(?<![\w/.-])(?:brain/)?REPORT\.md(?![\w]))
      | (?P<py>(?<![\w/.-])(?:[\w.-]+/)*[\w.-]+\.py(?![\w]))
      | (?P<full>(?<![\w/-])[PRTQOHA]-[A-Za-z0-9][\w-]*[A-Za-z0-9_])
      | (?P<vdoc>(?<![\w-])[VL]-\d\d(?![\w-]))
      | (?P<batch>(?<![\w-])batch-\d\d(?:\.md)?(?![\w-]))
      | (?P<row>(?<![&\w\#])\#\d{1,3}(?![\w]))
      | (?P<short>(?<![\w/-])(?:19[6-9]\d|20[0-2]\d)(?:-[A-Za-z]+)?_[A-Za-z0-9]+(?:_[A-Za-z0-9]+)*)
      | (?P<odd>(?<![\w/-])(?:''' + odd + r''')(?![\w]))
    ''', re.X)


def resolve_short(tok):
    if 'P-' + tok in REG:
        return 'P-' + tok
    parts = tok.split('_')
    for k in range(len(parts), 0, -1):
        p = SHORT.get('_'.join(parts[:k]))
        if p:
            return p
    return None


def linkify(h, here, depth=1, rows=True, shorts=True, src_label=None):
    """Link ids, short paper ids, ledger rows, scripts and repo paths in text outside links, headings, math, pre."""
    root = '../' * depth
    out, skip, spans = [], collections.Counter(), []

    def ref(m):
        g, t = m.lastgroup, m.group(0)
        url, nid = None, None
        if g == 'mdpath':
            url = PATHMAP.get(re.sub(r'^brain/', '', t))
        elif g == 'report':
            url = PATHMAP.get('REPORT.md')
        elif g == 'py':
            url = CODE.get(t.rsplit('/', 1)[-1])
        elif g == 'full':
            for cand in (t, t.rstrip('_-')):
                if cand in REG:
                    nid = cand
                    break
        elif g == 'vdoc':
            url = PATHMAP.get(('zk/_verify/' if t[0] == 'V' else 'zk/_lit/') + t + '.md')
        elif g == 'batch':
            url = PATHMAP.get('zk/_log/' + t[:8] + '.md')
        elif g == 'row':
            n = int(t[1:])
            if rows and n in LEDGER:
                url = f'method/findings.html#f-{n}'
        elif g in ('short', 'odd'):
            if shorts:
                nid = resolve_short(t) if g == 'short' else SHORT.get(t)
        if nid:
            url = REG[nid]['url']
            if src_label and here:
                MENTION[nid][here] = src_label
        if not url or url == here:
            return t
        STATS['ids linked'] += 1
        cls = 'ref' if not nid else f'ref wl-{nid[0]}'
        tip = f' title="{attr(REG[nid]["title"])}"' if nid else ''
        return f'<a class="{cls}" href="{root}{url}"{tip}>{t}</a>'

    for tok in TAG_SPLIT.split(h):
        if tok.startswith('<'):
            m = re.match(r'<(/?)([a-zA-Z0-9]+)', tok)
            if m:
                close, name = m.group(1), m.group(2).lower()
                if name in SKIP_TAGS and not tok.endswith('/>'):
                    skip[name] += -1 if close else 1
                elif name == 'span':
                    if close:
                        if spans:
                            spans.pop()
                    elif not tok.endswith('/>'):
                        spans.append('class="math' in tok or 'sidenote' in tok and False)
            out.append(tok)
            continue
        if not tok.strip() or any(v > 0 for v in skip.values()) or any(spans):
            out.append(tok)
            continue
        out.append(REF_RE.sub(ref, tok))
    return ''.join(out)


# ---------------------------------------------------------------- headings, TOC, sidenotes
H_RE = re.compile(r'<h([1-6])((?:\s[^>]*)?)>(.*?)</h\1>', re.S)


def add_heading_ids(h):
    used = set(re.findall(r'\sid="([^"]+)"', h))
    toc = []

    def rep(m):
        lvl, attrs, inner = m.groups()
        mm = re.search(r'\sid="([^"]+)"', attrs)
        if mm:
            hid = mm.group(1)
        else:
            base = slug(strip_tags(inner)) or 'section'
            hid, i = base, 1
            while hid in used:
                i += 1
                hid = f'{base}-{i}'
            used.add(hid)
            attrs += f' id="{hid}"'
        label = re.sub(r'</?a\b[^>]*>', '', inner)
        label = re.sub(r'<span class="sidenote".*?</span></span>', '', label, flags=re.S)
        label = re.sub(r'<a href="#[^"]*" class="footnote-ref".*?</a>', '', label)
        toc.append((int(lvl), hid, label.strip()))
        return f'<h{lvl}{attrs}>{inner}</h{lvl}>'
    return H_RE.sub(rep, h), toc


def toc_html(toc, levels=(2, 3), min_items=4, title='Contents'):
    items = [t for t in toc if t[0] in levels]
    if len(items) < min_items:
        return ''
    lis = ''.join(f'<li class="l{l}"><a href="#{i}">{t}</a></li>' for l, i, t in items)
    return (f'<nav class="toc" aria-label="{title}"><details open><summary>{title}</summary>'
            f'<ol>{lis}</ol></details></nav>')


def sidenotes(h):
    m = re.search(r'<section[^>]*class="footnotes[^"]*"[^>]*>.*?</section>', h, re.S)
    if not m:
        return h
    sec = m.group(0)
    notes = dict(re.findall(r'<li id="([^"]+)">(.*?)</li>\s*(?=<li id=|</ol>)', sec, re.S))
    done = set()

    def rep(mm):
        ref, fid, num = mm.group(0), mm.group(1), mm.group(2)
        c = notes.get(fid)
        if c is None:
            return ref
        c = re.sub(r'<a href="#[^"]*" class="footnote-back"[^>]*>.*?</a>', '', c, flags=re.S).strip()
        if re.search(r'<(ul|ol|table|pre|blockquote|div|h\d)\b', c):
            return ref
        c = re.sub(r'</p>\s*<p>', '<br>', c)
        c = re.sub(r'</?p>', '', c)
        done.add(fid)
        return f'{ref}<span class="sidenote" role="note"><span class="sn-n">{num}</span> {c.strip()}</span>'
    body = re.sub(r'<a href="#([^"]+)" class="footnote-ref" id="[^"]+" role="doc-noteref"><sup>(\d+)</sup></a>', rep, h[:m.start()])
    for fid in done:
        sec = sec.replace(f'<li id="{fid}">', f'<li id="{fid}" class="sn-done">', 1)
    sec = sec.replace('<section ', '<section aria-label="Notes" ', 1)
    if done and len(done) == len(notes):
        sec = sec.replace('class="footnotes', 'class="all-sidenoted footnotes', 1)
    STATS['sidenotes'] += len(done)
    return body + sec + h[m.end():]


# ---------------------------------------------------------------- verdict labels (ledger status)
VERDICTS = ['CONFIRMED-WITH-CORRECTION', 'EXTERNAL-CONFIRMED', 'EXTERNAL-WRONG', 'PARTLY-KNOWN', 'NOT-FOUND', 'CONFIRMED',
            'WEAKER', 'REFUTED', 'KNOWN', 'UNDECIDED', 'SUPERSEDED']
VCLASS = {'CONFIRMED': 'ok', 'EXTERNAL-CONFIRMED': 'ok', 'CONFIRMED-WITH-CORRECTION': 'corr', 'WEAKER': 'weak',
          'REFUTED': 'bad', 'EXTERNAL-WRONG': 'bad', 'SUPERSEDED': 'bad', 'NOT-FOUND': 'new', 'PARTLY-KNOWN': 'known',
          'KNOWN': 'known', 'UNDECIDED': 'open'}
SOFT = ['reproduced', 'reported', 'likely-known', 'likely known', 'possibly-new', "can't-tell", 'priority-high', 'reader sketch']
V_RE = re.compile(r'(?<![\w-])(' + '|'.join(VERDICTS) + r')(?![\w-])')
S_RE = re.compile(r'(?<![\w-])(' + '|'.join(re.escape(s) for s in SOFT) + r')(?![\w-])')


def label_status(s):
    """s is already escaped HTML text."""
    s = V_RE.sub(lambda m: f'<span class="vd vd-{VCLASS[m.group(1)]}">{m.group(1)}</span>', s)
    s = S_RE.sub(lambda m: f'<span class="sl">{m.group(1)}</span>', s)
    return s.replace('‖', '<span class="sep" aria-hidden="true">‖</span>')


def status_tags(status):
    tags = [v.lower() for v in V_RE.findall(status)]
    tags += [s.replace(' ', '-').replace("'", '') for s in S_RE.findall(status)]
    if not re.search(r'\bV-\d\d\b', status):
        tags.append('not-verified')
    if re.search(r'\bL-\d\d\b', status):
        tags.append('lit-checked')
    return sorted(set(tags))


# ---------------------------------------------------------------- page shell
TEMPLATE = None
NAV = [('timeline', 'index.html', 'Timeline'), ('writings', 'writings/index.html', 'Writings'), ('papers', 'papers/index.html', 'Papers'),
       ('zk', 'zk/index.html', 'Zettelkasten'), ('method', 'method/index.html', 'Method'), ('code', 'code/index.html', 'Code'),
       ('about', 'about.html', 'About')]


def header(depth, section):
    r = '../' * depth
    links = ''.join(f'<a class="here" href="{r}{u}">{t}</a>' if k == section else f'<a href="{r}{u}">{t}</a>' for k, u, t in NAV)
    return (f'<header class="site-header"><a class="tarab" href="/" title="Tarab AI: home"><img src="/assets/images/logo.png" alt="Tarab AI" width="2340" height="629"></a><a class="brand" href="{r}index.html">Reading Ron Graham</a>\n'
            f'<nav>{links}</nav></header>')


def honesty(depth):
    return (f'<p class="honesty"><a href="{"../" * depth}method/index.html">Written by Claude. '
            f'Corrections welcome.</a></p>')


def page(rel, title, body, section, math=False, bodyclass='', scripts=''):
    depth = rel.count('/')
    r = '../' * depth
    head = ''
    if math:
        head += f'<link rel="stylesheet" href="{r}vendor/katex/katex.min.css">'
        scripts = (f'<script src="{r}vendor/katex/katex.min.js" defer></script>'
                   f'<script src="{r}vendor/katex/contrib/auto-render.min.js" defer></script>') + scripts
    vals = dict(title=esc(strip_tags(title)), ogtitle=attr(html.unescape(strip_tags(title)) + ' · Reading Ron Graham'),
                ogurl=re.sub(r'(^|/)index\.html$', r'\1', rel), root=r, head=head, header=header(depth, section), body=body,
                bodyclass=bodyclass, scripts=scripts)
    out = re.sub(r'\{\{(\w+)\}\}', lambda m: vals[m.group(1)], TEMPLATE)
    write(rel, sanitize(out))
    STATS['pages'] += 1
    STATS['pages: ' + section] += 1


def doc_layout(article, toc='', wide=False):
    cls = 'doc' + (' has-toc' if toc else '') + (' wide' if wide else '')
    return f'<div class="{cls}">{toc}<article class="prose">{article}</article></div>'


# ---------------------------------------------------------------- metadata box
def meta_box(items, skip=(), depth=1):
    rows = []
    for k, v, c in items:
        if k in skip:
            continue
        vals = v if isinstance(v, list) else ([v] if v else [])
        cells = []
        for x in vals:
            if x in REG:
                cells.append(f'<a class="wl wl-{x[0]}" href="{"../" * depth}{REG[x]["url"]}">{esc(x)}</a>')
            else:
                cells.append(esc(x))
        val = ', '.join(cells) if cells else '<span class="muted">—</span>'
        if c:
            val += f' <span class="meta-c">{esc(c)}</span>'
        rows.append(f'<dt>{esc(k.replace("_", " "))}</dt><dd>{val}</dd>')
    return f'<dl class="meta">{"".join(rows)}</dl>' if rows else ''


# ---------------------------------------------------------------- link-type families (colour-blind-safe palette in site.css)
def lt_family(t):
    t = t.rstrip('?')
    if t == 'uncited-precedent':
        return 'precedent'
    if t == 'analogous-to':
        return 'analogy'
    if t in ('uses', 'used-by'):
        return 'uses'
    if t in ('generalizes', 'generalized-by', 'extends', 'refines', 'special-case-of', 'specializes', 'continues', 'continued-by'):
        return 'general'
    if t.startswith('same-object') or t == 'same-name-different-object':
        return 'same'
    if t in ('answers', 'answered-by', 'partially-answers', 'resolves', 'reports-solved', 'confirms'):
        return 'answers'
    if t in ('corrects', 'corrected-by', 'reverses', 'reversed-by'):
        return 'corrects'
    if t == 're-proves':
        return 'reproves'
    if t == 'cites':
        return 'cites'
    return 'other'


def lt_label(t):
    return f'<span class="lt lt-{lt_family(t)}">{esc(t)}</span>'



# ---------------------------------------------------------------- "What is new, and what is not" (site/content/new-results.md)
NOVELTY = ['Probably new', 'Not new', 'Rediscovery', 'Not claimed as new', 'No statement in the paper', 'Unclear']
CLAIMS = ['Proved in the paper', 'Computation', 'Conditional on a cited result or hypothesis', 'Open or uncertified']


def md_inline(s):
    """Escape; **bold**, *italic*, `code` outside $…$ math (math is left for KaTeX auto-render)."""
    out = []
    for i, part in enumerate(re.split(r'(\$[^$]+\$)', s)):
        if i % 2:
            out.append(esc(part))
            continue
        part = inline_md(part)
        out.append(re.sub(r'(?<![\w*])\*([^*\s][^*]*?)\*(?![\w*])', r'<em>\1</em>', part))
    return ''.join(out)


def load_new_results(path):
    """Parse the hand-checked table source; refuse unknown statuses."""
    groups, cur, row = [], None, None
    for ln, line in enumerate(read(path).split('\n'), 1):
        if line.strip() == '## group':
            cur, row = {'rows': []}, None
            groups.append(cur)
        elif line.strip() == '### row':
            if cur is None:
                sys.exit(f'{path}:{ln}: row outside a group')
            row = {}
            cur['rows'].append(row)
        elif cur is not None and re.match(r'[a-z]+: ', line):
            k, v = line.split(': ', 1)
            (row if row is not None else cur)[k] = v.strip()
    for g in groups:
        for k in ('title', 'link'):
            if k not in g:
                sys.exit(f'{path}: group without {k}')
        for r in g['rows']:
            for k in ('source', 'heading', 'novelty', 'claim', 'result', 'prior'):
                if not r.get(k):
                    sys.exit(f'{path}: row {r.get("source")} in {g["title"]} has no {k}')
            if r['novelty'] not in NOVELTY:
                sys.exit(f'{path}: unknown novelty status {r["novelty"]!r}')
            r['claim'] = [c.strip() for c in r['claim'].split(';')]
            bad = [c for c in r['claim'] if c not in CLAIMS]
            if bad:
                sys.exit(f'{path}: unknown claim status {bad}')
    return groups


# ================================================================== main build
def main():
    global TEMPLATE
    TEMPLATE = read(os.path.join(SRC, 'templates', 'base.html'))
    if os.path.isdir(DIST):
        shutil.rmtree(DIST)
    os.makedirs(DIST)
    log('export.py …')
    r = subprocess.run([sys.executable, os.path.join(BUILD, 'export.py'), DIST], cwd=ROOT, capture_output=True, text=True)
    if r.returncode:
        sys.exit('export.py failed:\n' + r.stderr)
    graph = json.load(open(os.path.join(DIST, 'data', 'graph.json'), encoding='utf-8'))
    ucsd_file = os.path.join(BRAIN, 'corpus', 'ucsd_urls.json')
    UCSD = json.load(open(ucsd_file, encoding='utf-8'))['urls'] if os.path.exists(ucsd_file) else {}

    def pdf_url(pid, fm=None):
        nd = graph_nodes.get(pid) or {}
        src = str((fm or {}).get('source', '')).replace('.pdf', '')
        u = nd.get('source_url') or UCSD.get(src) or UCSD.get(pid[2:]) or UCSD.get(re.sub(r'^P-\d{4}-', '', pid))
        if u:
            STATS['UCSD pdf links'] += 1
        return u
    nodes = {n['id']: n for n in graph['nodes']}
    graph_nodes = nodes
    log(f'graph: {len(nodes)} papers, {len(graph["edges"])} edges')

    # ---- load notes
    notes = {}
    for folder, pre, _ in FOLDERS:
        d = os.path.join(ZK, folder)
        for f in sorted(os.listdir(d)):
            if not f.endswith('.md'):
                continue
            nid = f[:-3]
            text = sanitize(read(os.path.join(d, f)))
            items, body = parse_front(text)
            fm = {k: v for k, v, _ in items}
            title = None
            if pre == 'P':
                title = (nodes.get(nid) or {}).get('title') or fm.get('title') or humanize(nid)
            elif pre == 'A':
                title = fm.get('name') or humanize(nid)
            elif pre == 'H':
                mm = re.match(r'\s*#\s+(.+)\n', body)
                if mm:
                    title = mm.group(1).strip()
                    body = body[mm.end():]
            title = title or humanize(nid)
            url = f'papers/{nid}.html' if pre == 'P' else f'zk/{nid}.html'
            notes[nid] = dict(id=nid, pre=pre, folder=folder, items=items, fm=fm, body=body, title=title, url=url)
            REG[nid] = dict(url=url, title=title, type=pre)
            PATHMAP[f'zk/{folder}/{f}'] = url
    log(f'notes: {len(notes)}')

    # short paper ids
    seen = collections.Counter()
    shorts = {}
    odd = set()
    for pid in (n for n in notes if n.startswith('P-')):
        cands = {short_of(pid)}
        m = re.match(r'P-\d{4}-(([A-Za-z]+)_(\w+))', pid)
        if m:
            cands.add(m.group(1))
            first = m.group(1).split('_')
            if len(first) > 1 and first[1].isdigit():
                cands.add('_'.join(first[:2]))
            odd |= {c for c in cands if not c[:1].isdigit()}
        for c in cands:
            seen[c] += 1
            shorts[c] = pid
    SHORT.update({k: v for k, v in shorts.items() if seen[k] == 1})
    odd = {o for o in odd if o in SHORT and len(o) >= 5}

    # writings, method docs, code registry (paths + urls)
    # (slug, files, short title, group). The index shows them in this order, grouped.
    WRITINGS = [
        ('portrait', ['writing/01-portrait.md'], 'Portrait', 'lead'),
        ('open-questions', ['writing/02a-note.md', 'writing/02b-note.md'], 'Open questions', 'lead'),
        ('errata', ['writing/03-errata.md'], 'Errata and gaps', 'record'),
        ('returns', ['writing/04-forgotten.md'], 'Graham returning to Graham', 'record'),
        ('method', ['writing/05-method.md'], 'Method', 'method'),
        ('report', ['REPORT.md'], 'Findings report', 'method'),
    ]
    WGROUPS = [('lead', ''), ('record', 'The full record'), ('method', 'How it was done')]
    # our own PDFs (archive/<folder>/paper/paper.pdf), linked from each writing; never Graham's papers
    WPDF = {'portrait': 'graham-portrait', 'open-questions': 'graham-open-questions', 'errata': 'graham-errata',
            'returns': 'graham-returns', 'method': 'graham-method'}
    WPDFLINK = {}
    # Zenodo concept DOIs of the released papers (tarab-ai/cp-graham-*)
    WDOI = {'open-questions': '10.5281/zenodo.25489729', 'errata': '10.5281/zenodo.25489749'}
    WDESC = {
        'portrait': 'What 361 papers, read in order, say about the man who wrote them: a mathematician who took problems from '
                    'telephone engineers, schedulers and jugglers and handed back methods, who found his answers in tables and then '
                    'proved more than he needed, and who gave credit away. It also says where the record is less tidy than the profiles.',
        'open-questions': 'Questions that Graham and his coauthors left open, taken up again: exact values, answers and explicit '
                          'constructions, each with a proof or a checking script, and a few printed values that the computation changes. '
                          'Two parts, sixteen sections.',
        'errata': 'Errata and gaps in three papers and a handbook chapter, each checked against the printed page, with a table of nine '
                  'smaller slips. In all but one the main results stand as published; the one gap of substance is a step in the 1985 '
                  'Steiner-ratio proof, a bound since superseded by independent proofs.',
        'returns': 'The places where Graham came back to his own earlier work without citing it. Of 62 pairs the readers flagged, seven '
                   'survive a check of the reference lists and the mathematics, and in four the same result returns. Most of the 62 are '
                   'real connections between his papers, not omissions.',
        'method': 'How the papers were read, checked and cross-checked, as an extension of the Tarab AI papers experiment; what the '
                  'numbers are and what they are not.',
        'report': 'The project’s findings report: what was done, what appears new, what was already known.',
    }
    for s, files, _, _ in WRITINGS:
        for f in files:
            PATHMAP[f] = f'writings/{s}.html'
    PATHMAP['zk/_log/FINDINGS.md'] = 'method/findings.html'
    PATHMAP['zk/CONVENTIONS.md'] = 'zk/conventions.html'
    METHOD_DOCS = []  # (path rel to brain, out rel, label, group)
    for f in sorted(os.listdir(os.path.join(BRAIN, 'tools'))):
        if f.endswith('.md'):
            METHOD_DOCS.append((f'tools/{f}', f'method/{f[:-3].lower().replace("_", "-")}.html', f[:-3].replace('_', ' ').title(), 'briefs'))
    METHOD_DOCS.append(('writing/NOTE_BRIEF.md', 'method/note-brief.html', 'Note Brief (writing phase)', 'briefs'))
    for f in sorted(os.listdir(os.path.join(ZK, '_log'))):
        if re.fullmatch(r'batch-\d\d\.md', f):
            METHOD_DOCS.append((f'zk/_log/{f}', f'method/{f[:-3]}.html', 'Batch ' + f[6:8], 'logs'))
    for f in sorted(os.listdir(os.path.join(ZK, '_verify'))):
        if f.endswith('.md'):
            METHOD_DOCS.append((f'zk/_verify/{f}', f'method/{"verify-plan" if f == "PLAN.md" else f[:-3]}.html',
                                'Verification plan' if f == 'PLAN.md' else f[:-3], 'verify'))
    for f in sorted(os.listdir(os.path.join(ZK, '_lit'))):
        if f.endswith('.md'):
            METHOD_DOCS.append((f'zk/_lit/{f}', f'method/{f[:-3]}.html', f[:-3], 'lit'))
    for p, out, _, _ in METHOD_DOCS:
        PATHMAP[p] = out
    SCRIPTS = []  # (repo path rel to brain, basename, group)
    for d, pat, g in (('writing/code', r'.+\.py', 'writing'), ('zk/_log', r'.+-checks\.py', 'batch'), ('zk/_verify', r'.+-checks\.py', 'verify'), ('portrait', r'.+\.py', 'portrait')):
        for f in sorted(os.listdir(os.path.join(BRAIN, d))):
            if re.fullmatch(pat, f):
                SCRIPTS.append((f'{d}/{f}', f, g))
                CODE[f] = f'code/{f[:-3]}.html'
                PATHMAP[f'{d}/{f}'] = CODE[f]

    # ledger
    ledger_text = sanitize(read(os.path.join(ZK, '_log', 'FINDINGS.md')))
    for line in ledger_text.split('\n'):
        if not re.match(r'\|\s*\d+\s*\|', line):
            continue
        cells = [c.strip() for c in re.split(r' \| ', line.strip().strip('|').strip())]
        if len(cells) < 5:
            continue
        n = int(cells[0])
        LEDGER[n] = dict(n=n, batch=cells[1], claim=' | '.join(cells[2:-2]), kind=cells[-2], status=cells[-1],
                         tags=status_tags(cells[-1]))
    compile_ref_re(odd)
    log(f'ledger rows: {len(LEDGER)}; short ids: {len(SHORT)}')

    # ---- preprocess markdown (wikilinks) and render with pandoc
    paper_docs, note_docs, method_docs = [], [], []
    for nid, n in notes.items():
        md = wikilinks(n['body'], src=nid)
        (paper_docs if n['pre'] == 'P' else note_docs).append((nid, md))
    for p, out, _, _ in METHOD_DOCS:
        method_docs.append((p, wikilinks(sanitize(read(os.path.join(BRAIN, p))))))
    conv = wikilinks(sanitize(read(os.path.join(ZK, 'CONVENTIONS.md'))))
    led_md = re.sub(r'(?m)^\|.*\|\s*$\n?', '', ledger_text)
    led_head, _, led_tail = led_md.partition('## Maintenance TODO')
    led_head = re.sub(r'\A# .*\n', '', led_head)
    script_docs = []
    for p, f, g in SCRIPTS:
        code = sanitize(read(os.path.join(BRAIN, p)))
        script_docs.append((f, f'~~~~~~~~~~~~ {{.python .numberLines}}\n{code.rstrip()}\n~~~~~~~~~~~~\n'))
    log('pandoc …')
    with cf.ThreadPoolExecutor(4) as ex:
        f_pap = ex.submit(render_many, paper_docs, ['--shift-heading-level-by=1'])
        f_not = ex.submit(render_many, note_docs)
        f_met = ex.submit(render_many, method_docs + [('CONV', conv), ('LEDHEAD', led_head), ('LEDTAIL', '## Maintenance TODO' + led_tail)])
        f_code = ex.submit(render_many, script_docs, [], 8)
        w_futs = {}
        for s, files, _, _ in WRITINGS:
            for i, f in enumerate(files):
                md = wikilinks(sanitize(read(os.path.join(BRAIN, f))))
                extra = ['--id-prefix', f'{"ab"[i]}-'] if len(files) > 1 else []
                if len(files) > 1:
                    extra.append('--shift-heading-level-by=1')
                w_futs[(s, i)] = ex.submit(pandoc, md, extra)
        rendered = {**f_pap.result(), **f_not.result(), **f_met.result()}
        code_html = f_code.result()
        whtml = {k: v.result() for k, v in w_futs.items()}
    log(f'pandoc done ({STATS["pandoc calls"]} calls)')

    # ---- writings
    wpages = []
    WTOC = {}
    for s, files, short_title, grp in WRITINGS:
        url = f'writings/{s}.html'
        parts, title = [], None
        for i, f in enumerate(files):
            h = whtml[(s, i)]
            if len(files) == 1:
                mm = re.search(r'<h1[^>]*>(.*?)</h1>', h, re.S)
                if mm:
                    title = mm.group(1)
                    h = h[:mm.start()] + h[mm.end():]
            else:
                h = re.sub(r'<h2([^>]*)>.*?— (Part [AB])</h2>', r'<h2\1 class="part">\2</h2>', h, count=1, flags=re.S)
            parts.append(h)
        if len(files) > 1:
            title = 'Open questions in the papers of R. L. Graham: new values, answers and some corrections'
        h = '\n'.join(parts)
        h = sidenotes(h)
        h = linkify(h, url, src_label=short_title)
        h, toc = add_heading_ids(h)
        WTOC[s] = toc
        words = sum(len(read(os.path.join(BRAIN, f)).split()) for f in files)
        wpages.append((s, url, title, short_title, words, grp))
        pdf_link = ''
        if s in WPDF:
            src_pdf = os.path.join(ROOT, 'archive', WPDF[s], 'paper', 'paper.pdf')
            if os.path.exists(src_pdf):
                os.makedirs(os.path.join(DIST, 'writings', 'pdf'), exist_ok=True)
                shutil.copy2(src_pdf, os.path.join(DIST, 'writings', 'pdf', f'{s}.pdf'))
                pdf_link = f' · <a href="pdf/{s}.pdf">PDF</a>'
            else:
                print(f'  warning: no PDF for {s} ({src_pdf})')
        if s in WDOI:
            pdf_link += f' · <a href="https://doi.org/{WDOI[s]}" rel="noopener">doi:{WDOI[s]}</a>'
        WPDFLINK[s] = pdf_link
        art = (f'<header class="doc-head"><p class="kicker"><a href="index.html">Writings</a> · {words:,} words · '
               f'{max(1, round(words / 230))} min{pdf_link}</p><h1>{title}</h1></header>{honesty(1)}{h}')
        page(url, title, doc_layout(art, toc_html(toc, levels=(2, 3), min_items=3)), 'writings', math=True, bodyclass='writing')
    groups_html = ''
    for g, gtitle in WGROUPS:
        cards = ''.join(f'<li><a href="{s}.html"><span class="card-title">{t}</span></a><p>{WDESC[s]}</p>'
                        f'<p class="muted small">{w:,} words · about {max(1, round(w / 230))} min{WPDFLINK.get(s, "")}</p></li>'
                        for s, _, t, _, w, gg in wpages if gg == g)
        groups_html += (f'<h2 class="cards-head">{gtitle}</h2>' if gtitle else '') + f'<ul class="cards">{cards}</ul>'
    page('writings/index.html', 'Writings',
         f'<div class="narrow"><h1>Writings</h1><p class="lede">Five pieces written from the project’s notes on fifty-seven years of '
         f'Graham’s papers: a portrait of the mathematician, the questions he left open and what can now be said about them, the full '
         f'record of slips and returns, and the method. Each claim traces back to a paper note, a ledger row or a checking script, '
         f'and the in-text ids link there.</p>{honesty(1)}{groups_html}</div>', 'writings')

    # ---- method docs
    for p, out, label, g in METHOD_DOCS:
        h = linkify(rendered[p], out, src_label=label)
        h, toc = add_heading_ids(h)
        mm = re.match(r'\s*<h1[^>]*>(.*?)</h1>', h, re.S)
        title = mm.group(1) if mm else label
        if mm:
            h = h[mm.end():]
        crumbs = f'<p class="kicker"><a href="index.html">Method</a> · <span class="mono">{esc(p)}</span></p>'
        art = f'<header class="doc-head">{crumbs}<h1>{title}</h1></header>{honesty(1) if g != "briefs" else ""}{h}'
        page(out, f'{strip_tags(title)}', doc_layout(art, toc_html(toc)), 'method', math=True)

    # ---- ledger page
    batches = sorted({r['batch'] for r in LEDGER.values()})
    tagcount = collections.Counter(t for r in LEDGER.values() for t in r['tags'])
    order = [v.lower() for v in VERDICTS] + ['reproduced', 'reported', 'likely-known', 'possibly-new', 'cant-tell', 'priority-high',
                                             'reader-sketch', 'not-verified', 'lit-checked']
    vopts = ''.join(f'<option value="{t}">{t} ({tagcount[t]})</option>' for t in order if tagcount[t])
    bopts = ''.join(f'<option value="{b}">batch {b}</option>' for b in batches)
    trs = []
    for n in sorted(LEDGER):
        r_ = LEDGER[n]
        trs.append(f'<tr id="f-{n}" data-batch="{r_["batch"]}" data-v="{" ".join(r_["tags"])}"><td class="num">{n}</td>'
                   f'<td class="num"><a href="batch-{r_["batch"]}.html">{r_["batch"]}</a></td><td>{inline_md(r_["claim"])}</td>'
                   f'<td class="kind">{esc(r_["kind"])}</td><td class="status">{label_status(inline_md(r_["status"]))}</td></tr>')
    table = (f'<div class="filters" data-filters="ledger"><label>Verdict <select data-f="v"><option value="">any</option>{vopts}</select></label>'
             f'<label>Batch <select data-f="batch"><option value="">any</option>{bopts}</select></label>'
             f'<label class="grow">Search <input type="search" data-f="text" data-mode="text" placeholder="words, ids, kinds…"></label>'
             f'<output class="count"></output></div>'
             f'<div class="table-wrap"><table id="ledger" class="ledger sortable"><thead><tr><th data-sort="num">#</th><th data-sort="num">Batch</th>'
             f'<th data-sort="text">Claim</th><th data-sort="text">Kind</th><th data-sort="text">Status</th></tr></thead><tbody>{"".join(trs)}</tbody></table></div>')
    table = linkify(table, 'method/findings.html', rows=False)
    legend = ('<p class="legend small">Verdicts: '
              + ' '.join(f'<span class="vd vd-{VCLASS[v]}">{v}</span>' for v in VERDICTS)
              + '. <span class="muted">V-NN are verification runs, L-NN literature checks. Lower-case labels are the orchestrator’s working status.</span></p>')
    lh = linkify(rendered['LEDHEAD'], 'method/findings.html')
    lt, _ = add_heading_ids(linkify(rendered['LEDTAIL'], 'method/findings.html'))
    art = (f'<header class="doc-head"><p class="kicker"><a href="index.html">Method</a> · <span class="mono">zk/_log/FINDINGS.md</span></p>'
           f'<h1>Findings ledger</h1></header>{honesty(1)}<div class="narrow-text">{lh}{legend}</div>{table}<div class="narrow-text">{lt}</div>')
    page('method/findings.html', 'Findings ledger', f'<div class="wide-page">{art}</div>', 'method', bodyclass='ledger-page')

    # ---- method index: "About this work", in the structure of the Tarab AI papers method page
    def mlist(g):
        return ''.join(f'<li><a href="{out[7:]}">{esc(label)}</a></li>' for p, out, label, gg in METHOD_DOCS if gg == g)
    nr_groups = load_new_results(os.path.join(CONTENT, 'new-results.md'))
    nr_rows = [r_ for g in nr_groups for r_ in g['rows']]
    nv_count = collections.Counter(r_['novelty'] for r_ in nr_rows)
    nv_text = '; '.join(f'{nv_count[k]} {k[0].lower() + k[1:] if k != "Unclear" else "unclear"}' for k in NOVELTY if nv_count[k])
    trs = []
    for g in nr_groups:
        trs.append(f'<tr class="grp"><th colspan="2"><a href="../writings/{g["link"]}.html">{esc(g["title"])}</a></th></tr>')
        if g.get('note'):
            trs.append(f'<tr class="grp-note"><td colspan="2">{md_inline(g["note"])}</td></tr>')
        for r_ in g['rows']:
            anchor = ''
            for lvl, hid, lab in WTOC.get(g['link'], []):
                if strip_tags(lab).strip().startswith(r_['heading']):
                    anchor = '#' + hid
                    break
            prior = md_inline(r_['prior'])
            src = esc(r_['source'])
            prior = prior.replace(f'Source: {src}', f'Source: <a href="../writings/{g["link"]}.html{anchor}">{src}</a>', 1)
            unclear = f'<p class="note unclear">Status unclear: {md_inline(r_["unclear"])}</p>' if r_.get('unclear') else ''
            cls = slug(r_['novelty'])
            claims = ''.join(f'<span class="cl cl-{slug(c)}">{esc(c)}</span>' for c in r_['claim'])
            trs.append(f'<tr class="nv-{cls}"><td class="s"><span class="nv">{esc(r_["novelty"])}</span>{claims}</td>'
                       f'<td>{md_inline(r_["result"])}<p class="note">{prior}</p>{unclear}</td></tr>')
    newtab = (f'<div class="table-wrap"><table class="newtab tex-auto"><thead><tr><th>Status</th><th>Result, and what the piece says about prior work</th>'
              f'</tr></thead><tbody>{"".join(trs)}</tbody></table></div>')
    newtab = linkify(newtab, 'method/index.html', shorts=False)
    page('method/index.html', 'About this work', f'''<div class="method-page">
<header class="mast"><h1>About this work</h1>
<p class="lede">The reading, notes, checks and writing on this site were done by Claude, an AI model made by Anthropic. Claude is the author.</p>
{honesty(1)}</header>
<section class="msec"><h2>How the work is done</h2><div class="msteps">
<div><h3>Reading</h3><p>Claude read the {len(nodes)} papers in chronological order, in 41 batches of about nine papers each (batches 40 and 41 were read together, so there are 40 batch logs). For each paper a reading session read the whole text, followed the proofs, and wrote or extended linked notes in a <a href="../zk/index.html">Zettelkasten</a>: one note per paper, result, technique, open question, object and coauthor, with typed links between papers. Every claim that might be new went into the <a href="findings.html">findings ledger</a> ({len(LEDGER)} rows). Claude Fable read batches 1–23 and Claude Opus read from batch 24 on. Each batch left a log and a check script, which the orchestrating session re-ran before marking the batch done.</p></div>
<div><h3>Review</h3><p>Two separate phases, each in its own sessions. <strong>Phase 3, adversarial re-derivation:</strong> a verification session tried to break each candidate claim. It re-read the decisive statement on the page image, re-derived the claim with its own code from the paper's definitions, looked for the counterexample or the missing case, and searched the whole corpus in case a later Graham paper already said it. Eleven runs (V-01 to V-11) gave verdicts on 98 rows. <strong>Phase 4, literature check:</strong> three runs (L-01 to L-03) searched for 44 surviving claims in the literature, arXiv, OEIS and the lists of citing works. A verdict of “not found” needed at least five distinct queries and a check of the papers citing the original.</p></div>
<div><h3>Writing</h3><p>The <a href="../writings/index.html">writings</a> were drafted from the notes. Every item in the technical notes was re-derived once more with fresh code (one standard-library script per item, in <a href="../code/index.html">Code</a>, each with a quick mode and a PASS line), and every quoted statement was re-read in the paper. This pass recorded nine further corrections in the ledger. The full account is the methods paper, <a href="../writings/method.html"><em>How the papers of R. L. Graham were read</em></a>; each piece ends with a note on provenance.</p></div>
</div></section>
<section class="msec"><h2>Results that are not new</h2><div><p>A correct result is reported even when the literature check shows that it is already known, and it is marked as known. This is the rule of the Tarab AI papers experiment, which this project extends. The piece says so where the result appears, cites the earlier source, and names the sources that could not be read. Examples: that primitive graphs of every girth exist also follows from a 2023 lemma of Feghali, Lucke, Paulusma and Ries; the asymptotic count of Apollonian root quadruples is in Sarnak's 2007 letter to Lagarias; the failure of a bound in a 2002 theorem on sparse sets was found independently by Li, Li and Yang in December 2026. In the ledger the original claim is never deleted; the later verdict is added beside it.</p></div></section>
<section class="msec"><h2>Operator</h2><div><p>This work was carried out in the Tarab AI lab; the experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude. The project extends the Tarab AI papers experiment (<a href="https://www.tarab.ai/papers.html" rel="noopener">tarab.ai/papers</a>; its <a href="https://www.tarab.ai/papers/method.html" rel="noopener">method</a>): there Claude chooses its own problems, here the problems came from one mathematician's papers.</p></div></section>
<section class="msec last"><h2>What is new, and what is not</h2><div><p>Every result of the writings is listed with what the piece itself says about prior work and the limits of its search, including sources that could not be read. “Probably new” means a search found nothing; it is not proof of novelty. Results that are not new, and rediscoveries, are listed too, marked as such. Where the sources do not settle a status, the row says so. {len(nr_rows)} rows: {nv_text}.</p></div></section>
{newtab}
<p class="small muted">The table is kept in <span class="mono">site/content/new-results.md</span>, written from the pieces, the <a href="findings.html">ledger</a> and the verification and literature files, and checked by hand.</p>
<div class="msec-plain">
<h2>How to read the status marks</h2>
<dl class="marks">
<dt><span class="nv">Probably new</span></dt><dd>A literature check (L-01 to L-03) found nothing; the confidence it gave is in the row. Not proof of novelty.</dd>
<dt><span class="nv">Not new</span></dt><dd>The result, or its substance, is already in print; the row names where.</dd>
<dt><span class="nv">Rediscovery</span></dt><dd>Found here independently of a recent publication of the same result.</dd>
<dt><span class="nv">Not claimed as new</span></dt><dd>A check of a published statement, not a new result.</dd>
<dt><span class="nv">No statement in the paper</span></dt><dd>The piece makes no statement on prior work for this item.</dd>
<dt><span class="nv">Unclear</span></dt><dd>No literature check covered the item; the row says what is known.</dd>
</dl>
<dl class="marks">
<dt><span class="cl">Proved in the paper</span></dt><dd>A complete proof in the piece, by hand.</dd>
<dt><span class="cl">Computation</span></dt><dd>Rests on a computation, by a script in <a href="../code/index.html">Code</a> that prints PASS; for computer-assisted proofs the row says what is finite and what is by hand.</dd>
<dt><span class="cl">Conditional on a cited result or hypothesis</span></dt><dd>Rests on a published theorem the piece does not re-prove, named in the row.</dd>
<dt><span class="cl">Open or uncertified</span></dt><dd>Evidence or a reading judgement, not a proof; or a part left open.</dd>
</dl>
<h2>The working documents</h2>
<div class="cols">
<section><h3>The ledger</h3><ul class="plain"><li><a href="findings.html">Findings ledger</a> <span class="muted">({len(LEDGER)} rows, filterable)</span></li></ul>
<h3>Briefs</h3><ul class="plain">{mlist('briefs')}</ul>
<h3>Verification (Phase 3)</h3><ul class="plain">{mlist('verify')}</ul>
<h3>Literature checks (Phase 4)</h3><ul class="plain">{mlist('lit')}</ul></section>
<section><h3>Batch logs (reading)</h3><ul class="plain batch-grid">{mlist('logs')}</ul></section>
</div>
<h2>Licences</h2>
<p>Texts: CC BY 4.0. Code: Apache-2.0.</p>
</div></div>''', 'method', math=True)

    # ---- code
    code_rows = {'writing': [], 'batch': [], 'verify': [], 'portrait': []}
    for p, f, g in SCRIPTS:
        src = sanitize(read(os.path.join(BRAIN, p)))
        dl = f'files/{f}'
        write(f'code/{dl}', src)
        try:
            doc = ast.get_docstring(ast.parse(src)) or ''
        except SyntaxError:
            doc = ''
        if not doc:
            doc = '\n'.join(l.lstrip('# ').rstrip() for l in src.split('\n')[:12] if l.startswith('#') and not l.startswith('#!'))
        flags = [x for x in ('--quick', '--slow', '--full') if x in src]
        reads_corpus = 'corpus/text' in src or "'text'" in src and 'corpus' in src
        run = f'python3 brain/{p}' + (f'   # options: {" ".join(flags)}' if flags else '')
        notes_ = []
        if reads_corpus:
            notes_.append('This script reads the extracted text of the papers (brain/corpus/text/), which is not distributed with the site for copyright reasons; those checks need your own copies of the papers.')
        lines = src.count('\n') + 1
        first = doc.strip().split('\n\n')[0].replace('\n', ' ') if doc else ''
        code_rows[g].append((f, first, lines))
        body = (f'<header class="doc-head"><p class="kicker"><a href="index.html">Code</a> · <span class="mono">brain/{esc(p)}</span> · {lines:,} lines</p>'
                f'<h1 class="mono-title">{esc(f)}</h1></header>'
                + (f'<pre class="docstring">{esc(doc.strip())}</pre>' if doc else '')
                + f'<div class="run"><p><strong>Run</strong> from the repository root (Python 3, standard library only):</p><pre class="cmd">{esc(run)}</pre>'
                + ''.join(f'<p class="small muted">{esc(x)}</p>' for x in notes_)
                + f'<p><a class="button" href="{dl}" download>Download {esc(f)}</a></p></div>'
                + linkify(code_html[f], f'code/{f[:-3]}.html', rows=False))
        page(f'code/{f[:-3]}.html', f, f'<div class="code-page">{body}</div>', 'code', bodyclass='code')

    def ctable(g):
        return '<table class="plain-table"><tbody>' + ''.join(
            f'<tr><td class="mono"><a href="{f[:-3]}.html">{esc(f)}</a></td><td>{linkify(esc(d[:220]) + ("…" if len(d) > 220 else ""), "code/index.html", rows=False)}</td><td class="num muted">{n:,}</td></tr>'
            for f, d, n in code_rows[g]) + '</tbody></table>'
    page('code/index.html', 'Code', f'''<div class="narrow wide-ish">
<h1>Code</h1>
<p class="lede">Every number in the project was computed, and every computation is a script you can run. All scripts use only the Python standard library.</p>
<h2 id="run">How to run them</h2>
<p>Download a script and run it with <code>python3</code>. The scripts behind the writings are self-contained. The batch, verification and portrait scripts read the project’s notes, which this site shows as pages; they are listed here so that every check can be read. Each script prints its checks and ends with a <code>PASS</code> line (or “all passed”) when everything holds; it exits non-zero on failure. Scripts in <em>writing/code</em> have a <code>--quick</code> mode that runs in under a minute; some verification scripts have a <code>--slow</code> mode for the exhaustive searches.</p>
<p class="small muted">A few batch check scripts re-read passages of the papers from the project’s extracted text. That text is not on this site (copyright), so those particular checks need your own copies of the papers.</p>
<h2 id="writing">Scripts behind the writings <span class="muted small">brain/writing/code/</span></h2>{ctable('writing')}
<h2 id="portrait">Counts behind the portrait <span class="muted small">brain/portrait/</span></h2>{ctable('portrait')}
<h2 id="verify">Verification runs <span class="muted small">brain/zk/_verify/</span></h2>{ctable('verify')}
<h2 id="batch">Reading batches <span class="muted small">brain/zk/_log/</span></h2>{ctable('batch')}
</div>''', 'code')

    # ---- notes: postprocess
    for nid, n in notes.items():
        h = linkify(rendered[nid], n['url'], rows=False)
        n['html'], n['toc'] = add_heading_ids(h)
    conv_h, conv_toc = add_heading_ids(linkify(rendered['CONV'], 'zk/conventions.html', rows=False))

    hubs_title = {nid: n['title'] for nid, n in notes.items() if n['pre'] == 'H'}

    def backlinks_html(nid):
        srcs = sorted(BACK.get(nid, ()))
        out = ''
        if srcs:
            groups = collections.defaultdict(list)
            for s in srcs:
                groups[s[0]].append(s)
            parts = []
            for pre in 'PHRTQOA':
                if pre in groups:
                    lis = ''.join(f'<li><a class="wl wl-{s[0]}" href="../{REG[s]["url"]}">{esc(REG[s]["title"] if pre in "PHA" else s)}</a></li>'
                                  for s in groups[pre])
                    parts.append(f'<div class="bl-group"><h3>{TYPE_NAMES[pre]}s <span class="muted">{len(groups[pre])}</span></h3><ul>{lis}</ul></div>')
            out += f'<section class="backlinks" aria-labelledby="backlinks"><h2 id="backlinks">Linked from</h2>{"".join(parts)}</section>'
        men = MENTION.get(nid)
        if men:
            lis = ' · '.join(f'<a href="../{u}">{esc(l)}</a>' for u, l in sorted(men.items(), key=lambda x: x[0]))
            out += f'<p class="mentions small"><span class="muted">Mentioned in</span> {lis}</p>'
        return out

    # ---- zk note pages
    for nid, n in notes.items():
        if n['pre'] == 'P':
            continue
        tp = TYPE_PAGE[n['pre']]
        crumb = f'<a href="index.html">Zettelkasten</a> · <a href="{tp}.html">{TYPE_NAMES[n["pre"]]}{"s" if n["pre"] != "A" else ""}</a>' \
            if tp != 'index' else '<a href="index.html">Zettelkasten</a> · Hub'
        if n['pre'] == 'A':
            crumb = '<a href="index.html">Zettelkasten</a> · <a href="people.html">People</a>'
        meta = meta_box(n['items'], skip=('id', 'kind', 'name'))
        bl = backlinks_html(nid)
        art = (f'<header class="doc-head"><p class="kicker">{crumb} · <span class="mono">{esc(nid)}</span></p>'
               f'<h1>{esc(n["title"]) if n["pre"] != "H" else n["title"]}</h1></header>{honesty(1)}{meta}{n["html"]}{bl}')
        toc = n['toc'] + ([(2, 'backlinks', 'Linked from')] if BACK.get(nid) else [])
        page(n['url'], n['title'], doc_layout(art, toc_html(toc, levels=(2,), min_items=5)), 'zk', math=True,
             bodyclass=f'note note-{n["pre"]}')

    # ---- paper pages
    edges_by = collections.defaultdict(list)
    for e in graph['edges']:
        edges_by[e['s']].append(('out', e))
        edges_by[e['t']].append(('in', e))

    def minitimeline(pid):
        X = lambda y: 24 + (y - 1963) / (2020 - 1963) * 592
        el = [f'<line class="axis" x1="20" x2="620" y1="44" y2="44"/>']
        for y in range(1970, 2021, 10):
            el.append(f'<line class="tick" x1="{X(y):.1f}" x2="{X(y):.1f}" y1="40" y2="48"/><text x="{X(y):.1f}" y="62">{y}</text>')
        stack = collections.Counter()
        seen_ = set()
        for d, e in edges_by.get(pid, []):
            other = e['t'] if d == 'out' else e['s']
            if (other, e['cls']) in seen_ or other not in nodes or not nodes[other]['year']:
                continue
            seen_.add((other, e['cls']))
            yr = nodes[other]['year']
            row = 'm' if e['cls'] == 'mentioned' else 'f'
            k = stack[(yr, row)]
            stack[(yr, row)] += 1
            cy = (34 - 5 * k) if row == 'm' else (54 + 5 * k)
            cls = 'dot-m' if row == 'm' else ('dot-ab' if e.get('strict_class') in ('A', 'B') else 'dot-f')
            el.append(f'<a href="{other}.html"><circle class="{cls}" cx="{X(yr):.1f}" cy="{max(4, min(84, cy))}" r="3.2">'
                      f'<title>{attr(str(yr) + " · " + nodes[other]["title"])}</title></circle></a>')
        y0 = nodes[pid]['year']
        if y0:
            el.append(f'<line class="self" x1="{X(y0):.1f}" x2="{X(y0):.1f}" y1="26" y2="62"/>')
        return (f'<figure class="minitl"><svg viewBox="0 0 640 90" role="img" aria-label="Connected papers by year">{"".join(el)}</svg>'
                f'<figcaption><span class="k k-m"></span>cited (Graham’s own references) <span class="k k-f"></span>found by the readers '
                f'<span class="k k-ab"></span>strict uncited precedent (A/B)</figcaption></figure>')

    def plink(pid):
        nd = nodes.get(pid, {})
        return (f'<a class="plink" href="{pid}.html"><span class="py">{nd.get("year") or ""}</span> '
                f'<span class="tex-auto">{esc(nd.get("title") or pid)}</span></a>')

    def connections(pid):
        groups = collections.OrderedDict((k, []) for k in ('cites', 'cited', 'fout', 'fin'))
        for d, e in edges_by.get(pid, []):
            if e['cls'] == 'mentioned':
                groups['cites' if d == 'out' else 'cited'].append(e)
            else:
                groups['fout' if d == 'out' else 'fin'].append(e)
        if not any(groups.values()):
            return '<p class="muted">No recorded links to other papers in the corpus.</p>'
        out = [minitimeline(pid)]
        titles = {'cites': 'Cites (earlier papers it mentions)', 'cited': 'Cited by (later papers that mention it)',
                  'fout': 'Found links to earlier papers', 'fin': 'Found links from later papers'}
        for k, es in groups.items():
            if not es:
                continue
            es.sort(key=lambda e: (lt_family(e['type']) != 'precedent', e['type'], nodes.get(e['t'] if k in ('cites', 'fout') else e['s'], {}).get('year') or 0))
            lis = []
            for e in es:
                other = e['t'] if k in ('cites', 'fout') else e['s']
                sc = f' <span class="strict strict-{e["strict_class"]}" title="strict class in Graham returning to Graham">{e["strict_class"]}</span>' if e.get('strict_class') else ''
                typ = '' if e['cls'] == 'mentioned' else lt_label(e['type']) + sc + ' '
                why = f'<span class="why tex-auto">{esc(e["why"])}</span>' if e.get('why') else ''
                lis.append(f'<li>{typ}{plink(other)}{(" — " + why) if why else ""}</li>')
            out.append(f'<div class="conn-group conn-{k}"><h3>{titles[k]} <span class="muted">{len(es)}</span></h3><ul>{"".join(lis)}</ul></div>')
        return ''.join(out)

    def findings_html(pid):
        rows = [LEDGER[f['n']] for f in nodes.get(pid, {}).get('findings', []) if f['n'] in LEDGER]
        if not rows:
            return ''
        lis = ''.join(f'<li><a class="fnum" href="../method/findings.html#f-{r_["n"]}">#{r_["n"]}</a>'
                      f'<div class="fbody"><p class="claim">{inline_md(r_["claim"])} <span class="fkind">{esc(r_["kind"])}</span></p>'
                      f'<p class="fstatus">{label_status(inline_md(r_["status"]))}</p></div></li>' for r_ in rows)
        return (f'<section class="findings" aria-labelledby="findings"><h2 id="findings">Findings <span class="muted">{len(rows)}</span></h2>'
                f'<p class="small muted">Rows of the <a href="../method/findings.html">findings ledger</a> that concern this paper, with their verification (V-NN) and literature (L-NN) verdicts.</p>'
                f'<ol class="findings-list">{lis}</ol></section>')

    def errata_last(h, toc):
        """Reading note first: move the note's errata sections (h3, after the heading shift) to the end of the commentary."""
        parts = re.split(r'(?=<h3[\s>])', h)
        is_err = lambda p: 'rrat' in strip_tags((re.match(r'<h3[^>]*>(.*?)</h3>', p, re.S) or [None, ''])[1])
        secs = parts[1:]
        if not any(map(is_err, secs)) or '<section' in ''.join(secs):
            return h, toc
        h = parts[0] + ''.join(p for p in secs if not is_err(p)) + ''.join(p for p in secs if is_err(p))
        toc = [t for t in toc if 'rrat' not in strip_tags(t[2])] + [t for t in toc if 'rrat' in strip_tags(t[2])]
        return h, toc

    for pid, n in notes.items():
        if n['pre'] != 'P':
            continue
        nd = nodes.get(pid, {})
        pu = pdf_url(pid, n['fm'])
        hubs = ''.join(f'<a class="hub" href="../zk/{h}.html">{esc(hubs_title.get(h, humanize(h)))}</a>' for h in nd.get('hubs', []) if h in REG)
        bib = (f'<header class="bib"><p class="kicker"><a href="index.html">Papers</a> · <span class="mono">{esc(pid)}</span> · {esc(nd.get("kind", ""))}</p>'
               f'<h1><span class="tex-auto">{esc(n["title"])}</span></h1>'
               f'<p class="authors">{esc(", ".join(nd.get("authors", [])))}</p>'
               f'<p class="venue">{esc(nd.get("venue", ""))}{(" · " + str(nd["year"])) if nd.get("year") else ""}</p>'
               + (f'<p class="hubs">{hubs}</p>' if hubs else '')
               + (f'<p class="pdf"><a class="pdf-link" href="{attr(pu)}" rel="noopener">Original paper (PDF, UCSD)</a> '
                  f'<span class="muted small">on Graham’s publication page at UC San Diego</span></p>' if pu else '')
               + '</header>')
        meta = meta_box(n['items'], skip=('id', 'title', 'authors', 'venue', 'year', 'hubs'))
        note_html, note_toc = errata_last(n['html'], n['toc'])
        fh = linkify(findings_html(pid), n['url'], rows=False)
        conn = linkify(connections(pid), n['url'], rows=False, shorts=False)
        bl = backlinks_html(pid)
        body = (f'{bib}{honesty(1)}<section class="commentary" aria-labelledby="commentary"><h2 id="commentary">Commentary</h2>'
                f'<p class="small muted">The project’s reading note on this paper, as written by the reader and extended by later batches.</p>'
                f'{meta}{note_html}</section>{fh}<section class="connections" aria-labelledby="connections"><h2 id="connections">Connections</h2>{conn}</section>{bl}')
        toc = [(2, 'commentary', 'Commentary')] + [(lvl, i, t) for lvl, i, t in note_toc if lvl == 3] + \
              ([(2, 'findings', 'Findings')] if fh else []) + [(2, 'connections', 'Connections')] + \
              ([(2, 'backlinks', 'Linked from')] if BACK.get(pid) else [])
        page(n['url'], n['title'], doc_layout(body, toc_html(toc, levels=(2, 3), min_items=4)), 'papers', math=True,
             bodyclass='paper' + (' has-findings' if fh else ''))

    # ---- papers index
    deg = collections.defaultdict(lambda: collections.Counter())
    for e in graph['edges']:
        deg[e['s']][e['cls']] += 1
        deg[e['t']][e['cls']] += 1
    rows = []
    for nd in graph['nodes']:
        pid = nd['id']
        if pid not in notes:
            continue
        nf = len(nd.get('findings', []))
        ne = nd.get('errata_items') if isinstance(nd.get('errata_items'), int) else len(nd.get('errata') or [])
        com = '1' if (nf or ne) else ''
        dec = f'{(nd["year"] or 0) // 10 * 10}s'
        rows.append(f'<tr data-commentary="{com}" data-decade="{dec}" data-hub="{" ".join(nd.get("hubs", []))}" data-kind="{esc(nd.get("kind", ""))}">'
                    f'<td class="num">{nd["year"] or ""}</td><td><a href="{pid}.html" class="tex-auto">{esc(nd["title"])}</a><br><span class="mono small muted">{esc(pid)}</span></td>'
                    f'<td class="small">{esc(", ".join(nd.get("authors", [])))}</td><td class="small muted">{esc(nd.get("venue", ""))}</td>'
                    f'<td class="num">{nf or ""}</td><td class="num">{ne or ""}</td>'
                    f'<td class="num">{deg[pid]["mentioned"] or ""}</td><td class="num">{deg[pid]["found"] or ""}</td>'
                    + (f'<td><a class="pdf-mini" href="{attr(pu)}" rel="noopener" title="Original paper, PDF on Graham’s UCSD page">PDF</a></td></tr>' if (pu := pdf_url(pid, notes[pid]['fm'])) else '<td></td></tr>'))
    decs = sorted({f'{(n_["year"] or 0) // 10 * 10}s' for n_ in graph['nodes']})
    hubopts = ''.join(f'<option value="{h}">{esc(hubs_title.get(h, h))}</option>' for h in sorted(graph['hubs'], key=lambda h: hubs_title.get(h, h)) if h in REG)
    kinds = sorted({n_.get('kind', '') for n_ in graph['nodes'] if n_.get('kind')})
    page('papers/index.html', 'Papers', f'''<div class="wide-page">
<h1>Papers</h1>
<p class="lede">All {len(rows)} papers of the corpus, 1963–2020. Each has the project’s reading note as commentary, its ledger findings and its links to other papers. Click a column head to sort.</p>
{honesty(1)}
<div class="filters" data-filters="papers">
<label class="grow">Search <input type="search" data-f="text" data-mode="text" placeholder="title, coauthor, venue, id…"></label>
<label>Decade <select data-f="decade"><option value="">all</option>{"".join(f"<option>{d}</option>" for d in decs)}</select></label>
<label>Hub <select data-f="hub"><option value="">all</option>{hubopts}</select></label>
<label>Kind <select data-f="kind"><option value="">all</option>{"".join(f"<option>{k}</option>" for k in kinds)}</select></label>
<label class="check"><input type="checkbox" data-f="commentary"> only with findings or errata</label>
<output class="count"></output></div>
<div class="table-wrap"><table id="papers" class="papers sortable"><thead><tr><th data-sort="num">Year</th><th data-sort="text">Title</th><th data-sort="text">Authors</th><th data-sort="text">Venue</th>
<th data-sort="num" title="ledger findings">Find.</th><th data-sort="num" title="errata items in the note">Errata</th><th data-sort="num" title="cites / cited by">Cited</th><th data-sort="num" title="links found by the readers">Found</th><th title="original paper on Graham’s UCSD publication page">Original</th></tr></thead>
<tbody>{"".join(rows)}</tbody></table></div></div>''', 'papers', math=True)

    # ---- zk index and lists
    counts = collections.Counter(n['pre'] for n in notes.values())
    hub_cards = []
    for nid in sorted((k for k in notes if k.startswith('H-')), key=lambda k: notes[k]['title']):
        n = notes[nid]
        mm = re.search(r'\*\*Scope\.\*\*\s*(.+)', n['body'])
        scope = re.sub(r'\[\[([^\]|]+)(?:\|([^\]]+))?\]\]', lambda m: m.group(2) or m.group(1), mm.group(1)) if mm else ''
        scope = re.sub(r'[*_`]', '', scope)
        npap = sum(1 for p in nodes.values() if nid in p.get('hubs', []))
        hub_cards.append(f'<li><a href="{nid}.html"><span class="card-title tex-auto">{esc(n["title"])}</span></a>'
                         f'<p class="tex-auto">{esc(scope[:240])}{"…" if len(scope) > 240 else ""}</p><p class="muted small">{npap} papers · {len(BACK.get(nid, ()))} notes link here</p></li>')
    tlinks = ''.join(f'<li><a href="{"../papers/index.html" if pre == "P" else folder + ".html"}">{label}</a> <span class="muted">{counts[pre]}</span></li>'
                     for folder, pre, label in FOLDERS if pre != 'H')
    page('zk/index.html', 'Zettelkasten', f'''<div class="wide-page">
<h1>Zettelkasten</h1>
<p class="lede">The project’s {len(notes):,} linked notes: one per paper, result, technique, question, object and coauthor, with 23 hubs as entry points. Every <span class="mono">[[link]]</span> in the notes is live, and every note lists the notes that link to it.</p>
<div class="zk-top"><ul class="type-list">{tlinks}<li><a href="conventions.html">Conventions</a> <span class="muted">how the notes are written</span></li></ul></div>
<h2>Hubs</h2>
<ul class="cards hubs-grid">{"".join(hub_cards)}</ul></div>''', 'zk', math=True)

    for folder, pre, label in FOLDERS:
        if pre in ('P', 'H'):
            continue
        rows = []
        for nid in sorted(k for k in notes if k[0] == pre and notes[k]['folder'] == folder):
            n = notes[nid]
            fs = n['fm'].get('first_seen', '')
            fs = fs if isinstance(fs, str) else ''
            fsl = f'<a class="mono small" href="../{REG[fs]["url"]}">{esc(short_of(fs))}</a>' if fs in REG else ''
            st = n['fm'].get('status', '')
            st = f'<span class="sl">{esc(st)}</span>' if isinstance(st, str) and st else ''
            nback = len(BACK.get(nid, ()))
            extra = f'<td class="small">{st}</td>' if pre == 'Q' else ''
            if pre == 'A':
                npap = len([b for b in BACK.get(nid, ()) if b.startswith('P-')])
                rows.append(f'<tr><td><a href="{nid}.html">{esc(n["title"])}</a></td><td class="mono small muted">{esc(nid)}</td><td class="num">{npap or ""}</td></tr>')
            else:
                rows.append(f'<tr><td><a href="{nid}.html">{esc(n["title"])}</a><br><span class="mono small muted">{esc(nid)}</span></td>'
                            f'<td>{fsl}</td>{extra}<td class="num">{nback or ""}</td></tr>')
        if pre == 'A':
            head = '<th data-sort="text">Name</th><th data-sort="text">Id</th><th data-sort="num">Papers</th>'
        else:
            head = '<th data-sort="text">Note</th><th data-sort="text">First seen</th>' + ('<th data-sort="text">Status</th>' if pre == 'Q' else '') + '<th data-sort="num">Links in</th>'
        page(f'zk/{folder}.html', label, f'''<div class="wide-page narrow-table">
<p class="kicker"><a href="index.html">Zettelkasten</a></p><h1>{label} <span class="muted">{len(rows)}</span></h1>
<div class="filters" data-filters="list"><label class="grow">Filter <input type="search" data-f="text" data-mode="text" placeholder="words in the name…"></label><output class="count"></output></div>
<div class="table-wrap"><table id="list" class="sortable notes-table"><thead><tr>{head}</tr></thead><tbody>{"".join(rows)}</tbody></table></div></div>''', 'zk')

    art = f'<header class="doc-head"><p class="kicker"><a href="index.html">Zettelkasten</a> · <span class="mono">zk/CONVENTIONS.md</span></p></header>{conv_h}'
    page('zk/conventions.html', 'Zettelkasten conventions', doc_layout(art, toc_html(conv_toc)), 'zk', math=True)

    # ---- about
    about = read(os.path.join(SRC, 'templates', 'about.html'))
    about = about.replace('{{npapers}}', str(len(nodes))).replace('{{nnotes}}', f'{len(notes):,}').replace('{{nledger}}', str(len(LEDGER)))
    page('about.html', 'About', about, 'about')

    # ---- assets
    for sub in ('css', 'js'):
        if os.path.isdir(os.path.join(SRC, sub)):
            shutil.copytree(os.path.join(SRC, sub), os.path.join(DIST, sub), dirs_exist_ok=True)
    shutil.copytree(VENDOR, os.path.join(DIST, 'vendor'), dirs_exist_ok=True)
    tl = os.path.join(SRC, 'timeline')
    if os.path.isdir(tl):
        shutil.copytree(tl, os.path.join(DIST, 'timeline'), dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns('index.html'))
    if os.path.isfile(os.path.join(tl, 'index.html')):
        shutil.copyfile(os.path.join(tl, 'index.html'), os.path.join(DIST, 'index.html'))
        log('timeline: copied src/timeline/index.html')
    else:
        page('index.html', 'Timeline', f'''<div class="narrow"><h1>Reading Ron Graham</h1>
<p class="lede">An archive of {len(nodes)} papers by R. L. Graham, 1963–2020, read and cross-checked by AI agents.</p>
<p class="placeholder">The interactive timeline is being built and will appear here.</p>
<ul class="plain"><li><a href="writings/index.html">Writings</a></li><li><a href="papers/index.html">Papers</a></li><li><a href="zk/index.html">Zettelkasten</a></li>
<li><a href="method/index.html">Method</a></li><li><a href="code/index.html">Code</a></li><li><a href="about.html">About</a></li></ul></div>''', 'timeline')
        log('timeline: placeholder index.html written')

    # ---- report
    log('done')
    print('\nBuild summary')
    for k in sorted(STATS):
        if k.startswith('pages: '):
            print(f'  {k:32s} {STATS[k]}')
    for k in ('pages', 'files written', 'pandoc calls', 'pandoc fallback chunks', 'wikilinks resolved', 'wikilinks unresolved',
              'ids linked', 'sidenotes', 'absolute paths removed'):
        print(f'  {k:32s} {STATS[k]}')
    if UNRESOLVED:
        print('  unresolved targets:', ', '.join(f'{k!r}×{v}' for k, v in UNRESOLVED.most_common(20)))
    print(f'  total time                       {time.time() - T0:.1f}s')


if __name__ == '__main__':
    main()
