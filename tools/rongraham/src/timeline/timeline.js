/* Timeline of Ron Graham's papers (dist/index.html). Owned by the timeline builder.
   Plain DOM + SVG, no dependencies (KaTeX is used for math in the side panel when present).
   Data: window.GRAPH_DATA from data/graph.js, else fetch('data/graph.json'). */
(function () {
  'use strict';

  var SVGNS = 'http://www.w3.org/2000/svg';
  var Y0 = 1963, Y1 = 2020, NY = Y1 - Y0 + 1;
  var APPLIED = ['H-combinatorial-algorithms', 'H-scheduling-and-worst-case-analysis', 'H-bell-labs-applied-origins',
    'H-coding-theory', 'H-graph-distance-matrices-and-addressing'];

  var FAMS = [
    { id: 'kin', label: 'Analogous, same object', v: '--f-kin', w: 1.6 },
    { id: 'builds', label: 'Uses, extends, generalizes', v: '--f-builds', w: 1.6 },
    { id: 'answers', label: 'Answers, fulfils, confirms', v: '--f-answers', w: 1.6 },
    { id: 'corrects', label: 'Corrects, reverses', v: '--f-corrects', w: 1.6 },
    { id: 'forgot-ab', label: 'Uncited return to own result (A, B)', v: '--f-forgot', w: 1.6, dash: '6 3' },
    { id: 'forgot', label: 'Uncited precedent (C, D, unchecked)', v: '--f-forgot', w: 1.1, dash: '2 3' },
    { id: 'other', label: 'Could apply, other', v: '--f-other', w: 1.4, dash: '1.5 2.5' }
  ];
  var FAMOF = {};
  'analogous-to same-object same-name-different-object contrasts-with'.split(' ').forEach(function (t) { FAMOF[t] = 'kin'; });
  ('uses used-by generalizes generalized-by extends continues continued-by refines special-case-of specializes ' +
    're-proves precursor-of predecessor').split(' ').forEach(function (t) { FAMOF[t] = 'builds'; });
  ('answers answered-by partially-answers resolves promise-fulfilled-by fulfils-promise-of partially-fulfils ' +
    'reports-solved confirms').split(' ').forEach(function (t) { FAMOF[t] = 'answers'; });
  'corrects corrected-by reverses reversed-by'.split(' ').forEach(function (t) { FAMOF[t] = 'corrects'; });
  var DRAW_ORDER = { ment: 0, other: 1, kin: 2, builds: 3, answers: 4, corrects: 5, forgot: 6, 'forgot-ab': 7 };

  var GLOSS = {
    'cites': 'Graham’s own paper refers to the earlier one.',
    'uncited-precedent': 'The later paper rebuilds or depends on the earlier one without citing it.',
    'analogous-to': 'Different problems that share a method, a structure or a construction.',
    'same-object': 'Both papers study the same mathematical object, often under different names.',
    'uses': 'One paper uses a result of the other.', 'used-by': 'One paper’s result is used by the other.',
    'generalizes': 'One paper generalizes a result of the other.', 'generalized-by': 'One paper’s result is generalized by the other.',
    'extends': 'One paper extends the other.', 're-proves': 'One paper proves again a result of the other.',
    'refines': 'One paper sharpens a result of the other.', 'special-case-of': 'One result is a special case of the other.',
    'answers': 'One paper answers a question raised in the other.', 'answered-by': 'A question in one paper is answered by the other.',
    'corrects': 'One paper corrects the other.', 'corrected-by': 'One paper is corrected by the other.',
    'could-apply-to': 'A method of one paper could be applied to a problem of the other (the project’s suggestion).'
  };
  var STRICT = {
    A: 'Class A in “Graham returning to Graham”: the same result or construction comes back, and the earlier paper is not cited.',
    B: 'Class B in “Graham returning to Graham”: the same technique is used again, and the earlier paper is not cited.',
    C: 'Class C on the strict check: related but different (thematic overlap, a shared classical tool, or a connection that exists only in the reader’s analysis).',
    D: 'Class D on the strict check: the earlier paper is in fact cited.'
  };

  // ---------- state ----------
  var S = { ment: 'veil', fams: new Set(FAMS.map(function (f) { return f.id; })), hub: '', dec: '', com: '', q: '', sides: 'domain' };
  var pinned = null, hovered = null, lastPointer = 'mouse';
  var nodes, edges, byId = {}, L = {}, svg, gArcs, gHits, gNodes, gMarks, gAxis, hlEls = [];
  var $ = function (id) { return document.getElementById(id); };
  var canvas, tip, detail, desk, ruler;

  // ---------- helpers ----------
  function el(name, attrs, parent) {
    var e = document.createElementNS(SVGNS, name);
    for (var k in attrs) e.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(e);
    return e;
  }
  function esc(s) { return String(s == null ? '' : s).replace(/[&<>"]/g, function (c) { return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]; }); }
  function hubName(h) { var s = h.replace(/^H-/, '').replace(/-/g, ' '); return s.charAt(0).toUpperCase() + s.slice(1); }
  function typeName(t) {
    if (t === 'cites') return 'Graham’s own citation';
    var q = /\?$/.test(t); t = t.replace(/\?$/, '');
    var s = t.replace(/-/g, ' '); s = s.charAt(0).toUpperCase() + s.slice(1);
    return q ? s + ' (tentative)' : s;
  }
  function isGraham(a) { return /^(R\.(\s*L\.)?|Ronald(\s+L\.)?|Ron)\s+Graham$/.test(a.trim()); }
  function coauthors(n) { return n.authors.filter(function (a) { return !isGraham(a); }); }
  function byline(n) {
    var c = coauthors(n);
    if (c.length === n.authors.length) return n.authors.join(', ');
    return c.length ? 'Graham with ' + c.join(', ') : 'Graham alone';
  }
  function clip(s, k) { s = String(s || ''); return s.length > k ? s.slice(0, k - 1).replace(/\s+\S*$/, '') + ' …' : s; }
  function famColor(f) { return 'var(' + (FAMS.filter(function (x) { return x.id === f; })[0] || { v: '--cite' }).v + ')'; }
  function math(tex, display) {
    if (window.katex) { try { return window.katex.renderToString(tex, { throwOnError: false, strict: false, displayMode: display }); } catch (e) { /* fall through */ } }
    return '<code>' + esc(tex) + '</code>';
  }
  function txt(s) {
    return esc(s)
      .replace(/\[\[(P-[^\]|#]+)(?:[|#][^\]]*)?\]\]/g, function (m, id) {
        return byId[id] ? '<a href="papers/' + id + '.html" data-pin="' + id + '">' + esc(byId[id].year + ' ' + clip(byId[id].title, 48)) + '</a>' : '<code>' + id + '</code>';
      })
      .replace(/\[\[([^\]|#]+)(?:[|#][^\]]*)?\]\]/g, '<code>$1</code>')
      .replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>')
      .replace(/(^|[^*])\*([^*\s][^*]*)\*/g, '$1<i>$2</i>')
      .replace(/`([^`]+)`/g, '<code>$1</code>');
  }
  function rich(s) {
    s = String(s || '');
    var re = /\$\$([\s\S]+?)\$\$|\$([^$\n]+?)\$/g, out = '', last = 0, m;
    while ((m = re.exec(s))) { out += txt(s.slice(last, m.index)) + math(m[1] || m[2], !!m[1]); last = re.lastIndex; }
    return out + txt(s.slice(last));
  }
  function verdict(status) {
    return String(status || '').split('‖').map(function (part) {
      part = part.trim();
      var m = part.match(/^((?:V|L)-\d+)\s+([A-Z][A-Z-]+)\s*(.*)$/);
      if (!m) return esc(part);
      var c = /REFUT|FALSE|WRONG|RETRACT/.test(m[2]) ? 'no' : /WEAK|CORRECTION|PARTIAL/.test(m[2]) ? 'weak' : /CONFIRM|VERIF/.test(m[2]) ? 'ok' : '';
      var who = m[1].charAt(0) === 'V' ? 'verification ' : 'literature ';
      return '<b class="' + c + '">' + esc(m[2].toLowerCase().replace(/-/g, ' ')) + '</b> <span class="id">' + who + m[1] + '</span> ' + rich(m[3].replace(/^[:;,]\s*/, ''));
    }).join('<br>');
  }

  // ---------- data ----------
  function prepare(G) {
    nodes = G.nodes.filter(function (n) { return n.year >= Y0 && n.year <= Y1; });
    nodes.forEach(function (n, i) {
      n.i = i; byId[n.id] = n;
      n.applied = n.hubs.some(function (h) { return APPLIED.indexOf(h) >= 0; });
      n.nErr = n.errata_items != null ? n.errata_items : 0;
      n.ledger = n.findings.length > 0;
      n.comm = n.ledger || n.nErr > 0;
      n.hay = (n.title + ' ' + n.authors.join(' ') + ' ' + n.year).toLowerCase();
      n.edges = [];
    });
    edges = G.edges.filter(function (e) { return byId[e.s] && byId[e.t]; });
    var pairCount = {};
    edges.forEach(function (e) {
      e.a = byId[e.s]; e.b = byId[e.t];
      if (e.cls === 'mentioned') e.fam = 'ment';
      else if (e.type === 'uncited-precedent') e.fam = (e.strict_class === 'A' || e.strict_class === 'B') ? 'forgot-ab' : 'forgot';
      else e.fam = FAMOF[e.type.replace(/\?$/, '')] || 'other';
      e.tentative = /\?$/.test(e.type);
      e.a.edges.push(e); e.b.edges.push(e);
    });
    edges.sort(function (x, y) { return DRAW_ORDER[x.fam] - DRAW_ORDER[y.fam]; });
    edges.forEach(function (e, i) {
      e.i = i;
      var k = e.s + '|' + e.t; e.k = pairCount[k] = (pairCount[k] == null ? 0 : pairCount[k] + 1);
    });
  }

  // ---------- layout ----------
  function computeLayout() {
    var W = Math.max(300, canvas.clientWidth);
    var narrow = W < 560;
    var Yh = narrow ? 56 : 64, pad = 30;
    var cx = Math.round(W / 2);
    var gap = narrow ? 24 : 29, colW = narrow ? 9 : 11;
    L = { W: W, H: pad * 2 + NY * Yh, Yh: Yh, pad: pad, cx: cx, gap: gap, colW: colW, narrow: narrow };
    L.maxBow = Math.max(40, cx - gap - 3 * colW - (narrow ? 8 : 18));
    L.span = (NY - 1) * Yh;
    var groups = {}, yearIdx = {};
    nodes.forEach(function (n) {
      var yi = yearIdx[n.year] = (yearIdx[n.year] || 0) + 1;
      n.side = S.sides === 'domain' ? (n.applied ? 1 : -1) : (yi % 2 ? -1 : 1);
      var key = n.year + ':' + n.side; (groups[key] = groups[key] || []).push(n);
    });
    Object.keys(groups).forEach(function (key) {
      var g = groups[key], k = g.length, cols = k <= 3 ? 1 : k <= 7 ? 2 : 3;
      g.forEach(function (n, i) {
        n.x = cx + n.side * (gap + (i % cols) * colW);
        n.y = yTop(n.year) + Yh * (0.12 + 0.76 * (i + 0.5) / k);
      });
    });
    edges.forEach(arcGeom);
  }
  function yTop(year) { return L.pad + (year - Y0) * L.Yh; }
  function arcGeom(e) {
    var a = e.a, b = e.b, sg = a.side;            // the arc lives on the side of the later paper
    var dy = Math.abs(a.y - b.y);
    var outer = sg > 0 ? Math.max(a.x, b.x, L.cx) : Math.min(a.x, b.x, L.cx);
    if (a.side === b.side) outer = sg > 0 ? Math.max(a.x, b.x) : Math.min(a.x, b.x);
    var bow = 7 + (L.maxBow - 7) * Math.pow(dy / L.span, 0.62) + e.k * 5;
    var c = outer + sg * bow * 4 / 3;
    e.d = 'M' + r1(a.x) + ',' + r1(a.y) + 'C' + r1(c) + ',' + r1(a.y) + ' ' + r1(c) + ',' + r1(b.y) + ' ' + r1(b.x) + ',' + r1(b.y);
    e.apx = outer + sg * bow; e.apy = (a.y + b.y) / 2;
    e.cross = a.side !== b.side;
  }
  function r1(v) { return Math.round(v * 10) / 10; }

  // ---------- render ----------
  function build() {
    svg = $('tl-svg');
    svg.textContent = '';
    gAxis = el('g', { class: 'axis' }, svg);
    var arcs = el('g', { class: 'arcs' }, svg);
    gArcs = arcs;
    gMarks = el('g', { class: 'marks' }, svg);
    gHits = el('g', { class: 'hits' }, svg);
    gNodes = el('g', { class: 'nodes' }, svg);
    edges.forEach(function (e) {
      e.el = el('path', { class: 'arc ' + (e.fam === 'ment' ? 'ment' : 'fam-' + e.fam) + (e.tentative && e.fam !== 'other' && e.fam !== 'forgot' && e.fam !== 'forgot-ab' ? ' tentative' : ''), 'data-e': e.i }, arcs);
      e.hit = el('path', { 'data-e': e.i }, gHits);
      if (e.fam === 'forgot-ab') {
        e.mark = el('g', { class: 'ab-mark' }, gMarks);
        el('circle', { r: 6 }, e.mark);
        el('text', {}, e.mark).textContent = e.strict_class;
      }
    });
    nodes.forEach(function (n) {
      var a = n.el = el('a', { class: 'node' + (n.kind === 'survey' || n.kind === 'popular' ? ' survey' : ''), href: 'papers/' + n.id + '.html', 'data-n': n.i,
        'aria-label': n.year + ', ' + n.title + (n.comm ? ', with commentary' : '') }, gNodes);
      el('circle', { class: 'hit', r: L.narrow ? 9 : 7 }, a);
      if (n.ledger) el('circle', { class: 'ring', r: 6 }, a);
      else if (n.nErr) el('circle', { class: 'ring errata', r: 6 }, a);
      el('circle', { class: 'dot', r: n.kind === 'research' ? 3.6 : 3.2 }, a);
    });
    place();
  }
  function place() {
    svg.setAttribute('viewBox', '0 0 ' + L.W + ' ' + L.H);
    svg.setAttribute('height', L.H);
    drawAxis();
    edges.forEach(function (e) {
      e.el.setAttribute('d', e.d); e.hit.setAttribute('d', e.d);
      if (e.halo) e.halo.setAttribute('d', e.d);
      if (e.mark) e.mark.setAttribute('transform', 'translate(' + r1(e.apx) + ',' + r1(e.apy) + ')');
    });
    nodes.forEach(function (n) { n.el.setAttribute('transform', 'translate(' + r1(n.x) + ',' + r1(n.y) + ')'); });
    var sides = document.querySelector('.tl-sides');
    sides.classList.toggle('alt', S.sides !== 'domain');
    var np = nodes.filter(function (n) { return !n.applied; }).length;
    sides.querySelector('.tl-side-l').textContent = S.sides === 'domain' ? 'Pure · ' + np : 'Sides alternate';
    sides.querySelector('.tl-side-r').textContent = S.sides === 'domain' ? 'Applied · ' + (nodes.length - np) : 'within each year';
  }
  function drawAxis() {
    gAxis.textContent = '';
    for (var d = 1960; d <= Y1; d += 10) {
      var yd = yTop(Math.max(d, Y0));
      if (d >= Y0) el('line', { class: 'yr-dec-line', x1: 0, x2: L.W, y1: yd, y2: yd }, gAxis);
      if (!L.narrow) el('text', { class: 'dec-big', x: 6, y: yd + 6 }, gAxis).textContent = d + 's';
    }
    el('line', { class: 'spine', x1: L.cx, x2: L.cx, y1: L.pad - 12, y2: L.H - L.pad + 12 }, gAxis);
    for (var y = Y0; y <= Y1; y++) {
      var yy = yTop(y) + 10, dec = y % 10 === 0;
      el('rect', { class: 'yr-lab-bg', x: L.cx - 15, y: yy - 6.5, width: 30, height: 13 }, gAxis);
      el('text', { class: 'yr-lab' + (dec ? ' dec' : ''), x: L.cx, y: yy }, gAxis).textContent = y;
    }
  }

  // ---------- filters ----------
  function nodeFilterActive() { return !!(S.hub || S.dec || S.com || S.q); }
  function applyFilters() {
    var toks = S.q.toLowerCase().split(/\s+/).filter(Boolean), active = nodeFilterActive(), count = 0;
    nodes.forEach(function (n) {
      var on = (!S.hub || n.hubs.indexOf(S.hub) >= 0) &&
        (!S.dec || Math.floor(n.year / 10) * 10 === +S.dec) &&
        (!S.com || (S.com === 'ledger' ? n.ledger : n.comm)) &&
        toks.every(function (t) { return n.hay.indexOf(t) >= 0; });
      n.on = on; if (on) count++;
      n.el.classList.toggle('off', !on);
      n.el.classList.toggle('match', on && toks.length > 0);
    });
    $('tl-qcount').textContent = active ? count + (count === 1 ? ' paper' : ' papers') : '';
    var root = document.querySelector('.tl-canvas');
    root.classList.toggle('ment-full', S.ment === 'full');
    edges.forEach(function (e) {
      var vis = (e.fam === 'ment' ? S.ment !== 'off' : S.fams.has(e.fam)) && (!active || e.a.on || e.b.on);
      e.vis = vis;
      var d = vis ? '' : 'none';
      e.el.style.display = d; e.hit.style.display = d;
      if (e.halo) e.halo.style.display = d;
      if (e.mark) e.mark.style.display = d;
    });
    refocus();
  }

  // ---------- focus / highlight ----------
  function clearHl() { for (var i = 0; i < hlEls.length; i++) hlEls[i].classList.remove('hl', 'me'); hlEls = []; }
  function hl(x, me) { x.classList.add('hl'); if (me) x.classList.add('me'); hlEls.push(x); }
  function highlight(sel) {
    clearHl();
    if (!sel) { svg.classList.remove('focus'); return; }
    svg.classList.add('focus');
    if (sel.node) {
      var n = sel.node; hl(n.el, true);
      for (var i = 0; i < n.edges.length; i++) {
        var e = n.edges[i]; if (!e.vis) continue;
        hl(e.el); if (e.halo) hl(e.halo); if (e.mark) hl(e.mark);
        hl((e.a === n ? e.b : e.a).el);
      }
    } else {
      var a = sel.arc; hl(a.el); if (a.halo) hl(a.halo); if (a.mark) hl(a.mark); hl(a.a.el, true); hl(a.b.el, true);
    }
  }
  function current() { return hovered || pinned; }
  function refocus() { highlight(current()); }

  var panelTimer = 0, panelFor = undefined;
  function schedulePanel(immediate) {
    clearTimeout(panelTimer);
    var sel = current();
    if (immediate) renderPanel(sel); else panelTimer = setTimeout(function () { renderPanel(current()); }, 90);
  }

  function enter(sel) { hovered = sel; highlight(sel); showTip(sel); if (!L.narrow || !isSheet()) schedulePanel(false); }
  function leave() { hovered = null; hideTip(); refocus(); schedulePanel(false); }
  function pin(sel, opts) {
    pinned = sel; hovered = null; hideTip(); refocus(); schedulePanel(true);
    if (isSheet()) detail.classList.toggle('open', !!sel);
    var id = sel ? (sel.node ? sel.node.id : 'e' + sel.arc.s + '~' + sel.arc.t) : '';
    try { history.replaceState(null, '', id ? '#' + encodeURIComponent(id) : location.pathname + location.search); } catch (e) { /* file:// */ }
    if (opts && opts.scroll && sel) scrollToY(sel.node ? sel.node.y : sel.arc.apy);
  }
  function isSheet() { return window.matchMedia('(max-width:760px)').matches; }

  // ---------- tooltip ----------
  function showTip(sel) {
    if (!sel || isSheet()) return hideTip();
    var h, x, y, left;
    if (sel.node) {
      var n = sel.node, c = coauthors(n), note = [];
      if (n.findings.length) note.push(n.findings.length + (n.findings.length > 1 ? ' findings' : ' finding') + ' in the ledger');
      if (n.nErr) note.push(n.nErr + (n.nErr > 1 ? ' errata' : ' erratum') + ' found by reading');
      h = '<span class="t-y">' + n.year + (n.kind !== 'research' ? ' · ' + n.kind : '') + '</span><span class="t-t">' + esc(n.title) + '</span>' +
        '<span class="t-a">' + esc(c.length === n.authors.length ? n.authors.join(', ') : c.length ? 'with ' + c.join(', ') : 'Graham alone') + '</span>' +
        '<span class="t-v">' + esc(clip(n.venue, 110)) + '</span>' + (note.length ? '<span class="t-c">' + note.join(' · ') + '</span>' : '');
      x = n.x; y = n.y; left = n.side < 0;
    } else {
      var e = sel.arc;
      h = '<span class="t-arc"><b style="color:' + famColor(e.fam) + '">' + esc(typeName(e.type)) + '</b>' + (e.strict_class ? ' · class ' + e.strict_class : '') +
        '<br>' + e.a.year + ' ⇢ ' + e.b.year + (e.cross ? ' · crosses the spine' : '') + '</span>';
      x = sel.px; y = sel.py; left = x > L.cx;
    }
    tip.innerHTML = h; tip.hidden = false;
    tip.style.top = Math.round(y - 12) + 'px';
    if (left) { tip.style.left = ''; tip.style.right = Math.round(L.W - x + 14) + 'px'; }
    else { tip.style.right = ''; tip.style.left = Math.round(x + 14) + 'px'; }
  }
  function hideTip() { tip.hidden = true; }

  // ---------- side panel ----------
  function renderPanel(sel) {
    var key = sel ? (sel.node ? sel.node.id : 'e' + sel.arc.i) : '';
    if (key === panelFor) return;
    panelFor = key;
    var h = sel ? (sel.node ? nodePanel(sel.node) : arcPanel(sel.arc)) : overview();
    if (sel && pinned === sel) h = '<button type="button" class="close" data-act="unpin" aria-label="Close">×</button>' + h;
    detail.innerHTML = h;
  }
  function overview() {
    var nf = edges.filter(function (e) { return e.cls === 'found'; }).length, nm = edges.length - nf;
    var ab = edges.filter(function (e) { return e.fam === 'forgot-ab'; }).sort(function (x, y) { return x.strict_class < y.strict_class ? -1 : x.strict_class > y.strict_class ? 1 : x.a.year - y.a.year; });
    var cross = { ap: 0, pa: 0 };
    edges.forEach(function (e) { if (e.a.applied !== e.b.applied) cross[e.b.applied ? 'ap' : 'pa']++; });
    var h = '<p class="hint">Hover a paper or an arc to read it here. Click a paper to open its page; click an arc to keep it.</p>' +
      '<h3>In the timeline</h3><div class="stats">' +
      '<b>' + nodes.length + '</b><span>papers, 1963–2020</span>' +
      '<b>' + nm + '</b><span>citations Graham made to his own earlier papers</span>' +
      '<b>' + nf + '</b><span>connections found by the project</span>' +
      '<b>' + nodes.filter(function (n) { return n.comm; }).length + '</b><span>papers with commentary (findings or errata)</span></div>' +
      '<h3>Across the spine</h3><p>An arc lives on the side of the later paper. When its other end reaches across the spine, a problem moved between applied and pure work: <b>' +
      cross.ap + '</b> links run from an earlier applied paper to a later pure one, <b>' + cross.pa + '</b> the other way.</p>' +
      '<h3>Coming back to his own results</h3><p>The ' + ab.length + ' strict cases of the catalogue <a href="writings/returns.html">Graham returning to Graham</a>, where a later paper comes back to his own earlier result or technique without citing it:</p>';
    ab.forEach(function (e) {
      h += '<div class="ab" data-arc="' + e.i + '"><span class="cls">' + e.strict_class + '</span><span class="ab-t">' + e.a.year + ' ' + esc(clip(e.a.title, 60)) +
        ' <span class="id">⇠</span> ' + e.b.year + ' ' + esc(clip(e.b.title, 60)) + '</span></div>';
    });
    return h;
  }
  function linkRow(e, from) {
    var o = e.a === from ? e.b : e.a;
    return '<div class="lk" data-arc="' + e.i + '"><span class="sw" style="background:' + (e.fam === 'ment' ? 'var(--muted)' : famColor(e.fam)) + '"></span>' +
      '<span class="lt">' + esc(clip(o.title, 70)) + ' <small>' + o.year + '</small></span>' +
      '<span class="ty">' + esc(e.fam === 'ment' ? (o === e.b ? 'cites this earlier paper' : 'cited by this later paper') : typeName(e.type) + (e.strict_class ? ' · class ' + e.strict_class : '')) + '</span></div>';
  }
  function nodePanel(n) {
    var h = '<p class="meta">' + n.year + ' · ' + esc(n.kind) + ' · ' + (n.applied ? 'applied' : 'pure') + ' · <span class="id">' + esc(n.id) + '</span></p>' +
      '<h2>' + esc(n.title) + '</h2><p class="by">' + esc(byline(n)) + '</p><p class="venue">' + esc(n.venue) + '</p>';
    if (n.hubs.length) h += '<ul class="tags">' + n.hubs.map(function (x) { return '<li><button type="button" data-hub="' + esc(x) + '" title="Show only this theme">' + esc(hubName(x)) + '</button></li>'; }).join('') + '</ul>';
    if (n.findings.length) {
      h += '<h3>Commentary · findings ledger</h3><ol>';
      n.findings.forEach(function (f) {
        h += '<li class="f"><span class="fn">#' + f.n + '</span><span class="claim">' + rich(f.claim) + '</span><span class="verdict">' + verdict(f.status) + '</span></li>';
      });
      h += '</ol>';
    }
    if (n.nErr) {
      h += '<h3>Errata found by reading · ' + n.nErr + '</h3>';
      (n.errata || []).slice(0, 3).forEach(function (x) { h += '<div class="err">' + rich(x) + '</div>'; });
      if (n.nErr > 3) h += '<p class="more">and ' + (n.nErr - 3) + ' more on the paper page.</p>';
    }
    if (!n.comm) h += '<h3>Commentary</h3><p class="hint">No findings or errata recorded for this paper.</p>';
    var vis = n.edges.filter(function (e) { return e.cls === 'found'; }), ment = n.edges.filter(function (e) { return e.cls !== 'found'; });
    var cites = ment.filter(function (e) { return e.a === n; }).length;
    h += '<h3>Links</h3><p>Cites ' + cites + ' earlier and is cited by ' + (ment.length - cites) + ' later Graham papers; ' + vis.length + ' connection' + (vis.length === 1 ? '' : 's') + ' found by the project.</p>';
    vis.sort(function (x, y) { return DRAW_ORDER[y.fam] - DRAW_ORDER[x.fam]; }).forEach(function (e) { h += linkRow(e, n); });
    ment.slice(0, 12).forEach(function (e) { h += linkRow(e, n); });
    if (ment.length > 12) h += '<p class="more">and ' + (ment.length - 12) + ' more citations.</p>';
    h += '<p class="opens"><a class="open" href="papers/' + n.id + '.html">Open the paper page →</a>' +
      (/^https:\/\/mathweb\.ucsd\.edu\//.test(n.source_url || '') ? '<a class="open pdf" href="' + esc(n.source_url) + '" target="_blank" rel="noopener">Original paper (PDF) ↗</a>' : '') + '</p>';
    return h;
  }
  function arcPanel(e) {
    var subj = e.cls === 'mentioned' ? e.a : (byId[e.recorded_in && e.recorded_in[0]] || e.a), obj = subj === e.a ? e.b : e.a;
    var col = e.fam === 'ment' ? 'var(--muted)' : famColor(e.fam);
    var t = e.type.replace(/\?$/, '');
    var h = '<p class="meta">' + (e.cls === 'found' ? 'Connection found by the project' : 'Citation in Graham’s own paper') + '</p>' +
      '<h2><span style="color:' + col + '">' + esc(typeName(e.type)) + '</span>' + (e.strict_class ? ' <span class="cls" style="background:' + col + '">' + e.strict_class + '</span>' : '') + '</h2>';
    if (GLOSS[t]) h += '<p>' + GLOSS[t] + '</p>';
    var verb = e.cls === 'mentioned' ? 'cites' : t.replace(/-/g, ' ');
    h += '<div class="pair"><span class="py">' + subj.year + '</span><a href="papers/' + subj.id + '.html" data-pin="' + subj.id + '">' + esc(subj.title) + '</a>' +
      '<span class="dir">' + esc(verb) + (e.tentative ? ' (tentative)' : '') + '</span>' +
      '<span class="py">' + obj.year + '</span><a href="papers/' + obj.id + '.html" data-pin="' + obj.id + '">' + esc(obj.title) + '</a></div>';
    if (e.cross) h += '<p>This link crosses the spine: from ' + (e.b.applied ? 'applied' : 'pure') + ' work (' + e.b.year + ') to ' + (e.a.applied ? 'applied' : 'pure') + ' work (' + e.a.year + ').</p>';
    if (e.type === 'uncited-precedent') h += '<p>' + (STRICT[e.strict_class] || 'Not in the strict catalogue of “Graham returning to Graham”; the reader’s tag only.') + '</p>';
    if (e.strict_why) h += '<h3>Strict verdict</h3><p class="why">' + rich(e.strict_why) + '</p>';
    var why = String(e.why || '').replace(/^[\s.,;:—–-]+/, '');
    h += '<h3>Why</h3>' + (why ? '<p class="why">' + rich(why) + '</p>' : '<p class="hint">No comment recorded with this link.</p>');
    if (e.recorded_in && e.recorded_in.length) h += '<p class="more">Recorded in the note' + (e.recorded_in.length > 1 ? 's' : '') + ' of ' + e.recorded_in.map(function (r) { return '<span class="id">' + esc(r) + '</span>'; }).join(', ') + '.</p>';
    return h;
  }

  // ---------- scrolling ----------
  function svgTop() { return svg.getBoundingClientRect().top + window.scrollY; }
  function topOffset() { var h = document.querySelector('.site-header'); var hs = h && getComputedStyle(h).position; return ((hs === 'sticky' || hs === 'fixed') ? h.offsetHeight : 0) + 32; }
  function scrollToY(y, alignTop) {
    var off = topOffset();
    var visH = (isSheet() && !alignTop ? window.innerHeight * 0.42 : window.innerHeight) - off;
    var target = alignTop ? svgTop() + y - off : svgTop() + y - off - visH / 2;
    window.scrollTo({ top: Math.max(0, target), behavior: window.matchMedia('(prefers-reduced-motion:reduce)').matches ? 'auto' : 'smooth' });
  }

  // ---------- decade ruler ----------
  var R = {};
  function buildRuler() {
    ruler.textContent = '';
    if (!ruler.offsetHeight) return;
    var w = ruler.clientWidth, h = ruler.clientHeight, pad = 16;
    var s = el('svg', { width: w, height: h, role: 'presentation' }, ruler);
    R = { s: s, h: h, pad: pad, w: w, y: function (yr) { return pad + (yr - Y0) / NY * (h - 2 * pad); } };
    var cxr = w - 17, per = {};
    nodes.forEach(function (n) { var k = n.year + (n.applied ? 'a' : 'p'); per[k] = (per[k] || 0) + 1; });
    el('line', { class: 'rl-axis', x1: cxr, x2: cxr, y1: pad, y2: h - pad }, s);
    var bh = Math.max(1, (h - 2 * pad) / NY - 1);
    for (var y = Y0; y <= Y1; y++) {
      var p = per[y + 'p'] || 0, a = per[y + 'a'] || 0;
      if (p) el('rect', { class: 'rl-bar', x: cxr - p * 1.25, y: R.y(y), width: p * 1.25, height: bh }, s);
      if (a) el('rect', { class: 'rl-bar ap', x: cxr, y: R.y(y), width: a * 1.25, height: bh }, s);
    }
    for (var d = 1970; d <= 2020; d += 10) {
      el('line', { class: 'rl-tick', x1: cxr - 16, x2: cxr + 14, y1: R.y(d), y2: R.y(d) }, s);
      el('text', { class: 'rl-dec', x: 5, y: R.y(d) - 3 }, s).textContent = d;
    }
    el('text', { class: 'rl-dec', x: 5, y: R.y(Y0) + 8 }, s).textContent = Y0;
    R.view = el('rect', { class: 'rl-view', x: 2, width: w - 4, rx: 2 }, s);
    var drag = false;
    function go(ev) {
      var r = s.getBoundingClientRect(), yr = Y0 + (ev.clientY - r.top - pad) / (h - 2 * pad) * NY;
      yr = Math.max(Y0, Math.min(Y1 + 1, yr));
      window.scrollTo({ top: svgTop() + L.pad + (yr - Y0) * L.Yh - topOffset() - (window.innerHeight - topOffset()) / 3 });
    }
    s.addEventListener('pointerdown', function (ev) { drag = true; s.setPointerCapture(ev.pointerId); go(ev); });
    s.addEventListener('pointermove', function (ev) { if (drag) go(ev); });
    s.addEventListener('pointerup', function () { drag = false; });
    updateRuler();
  }
  function updateRuler() {
    if (!R.view) return;
    var off = topOffset(), top0 = svgTop();
    var a = (window.scrollY + off - top0 - L.pad) / L.Yh + Y0, b = (window.scrollY + window.innerHeight - top0 - L.pad) / L.Yh + Y0;
    a = Math.max(Y0, Math.min(Y1 + 1, a)); b = Math.max(Y0, Math.min(Y1 + 1, b));
    R.view.setAttribute('y', R.y(a)); R.view.setAttribute('height', Math.max(2, R.y(b) - R.y(a)));
  }

  // ---------- controls ----------
  function seg(id, key, cb) {
    var box = $(id);
    function sync() { box.querySelectorAll('button').forEach(function (b) { b.setAttribute('aria-checked', String(b.dataset.v === S[key])); }); }
    box.addEventListener('click', function (ev) { var b = ev.target.closest('button'); if (!b) return; S[key] = b.dataset.v; sync(); cb(); });
    sync(); return sync;
  }
  function buildControls(G) {
    var fl = $('tl-fams'), cnt = {};
    edges.forEach(function (e) { cnt[e.fam] = (cnt[e.fam] || 0) + 1; });
    FAMS.forEach(function (f) {
      var li = document.createElement('li');
      li.innerHTML = '<button type="button" aria-pressed="true" data-fam="' + f.id + '"><svg width="26" height="10" aria-hidden="true"><path d="M1 8 Q13 -2 25 8" fill="none" stroke="' + famColor(f.id) +
        '" stroke-width="' + f.w + '"' + (f.dash ? ' stroke-dasharray="' + f.dash + '"' : '') + ' stroke-linecap="round"/></svg><span>' + f.label + '</span><span class="n">' + (cnt[f.id] || 0) + '</span></button>';
      fl.appendChild(li);
    });
    function syncFams() { fl.querySelectorAll('button').forEach(function (b) { b.setAttribute('aria-pressed', String(S.fams.has(b.dataset.fam))); }); }
    fl.addEventListener('click', function (ev) {
      var b = ev.target.closest('button'); if (!b) return;
      var f = b.dataset.fam; if (S.fams.has(f)) S.fams.delete(f); else S.fams.add(f);
      syncFams(); applyFilters();
    });
    $('tl-fam-all').onclick = function () { FAMS.forEach(function (f) { S.fams.add(f.id); }); syncFams(); applyFilters(); };
    $('tl-fam-none').onclick = function () { S.fams.clear(); syncFams(); applyFilters(); };
    var syncMent = seg('tl-ment', 'ment', applyFilters);
    var syncSides = seg('tl-sides', 'sides', function () { computeLayout(); place(); applyFilters(); });
    var hub = $('tl-hub'), hubs = (G.hubs || []).slice();
    hubs.forEach(function (x) { var o = document.createElement('option'); o.value = x; o.textContent = hubName(x) + (APPLIED.indexOf(x) >= 0 ? ' (applied)' : ''); hub.appendChild(o); });
    var dec = $('tl-dec');
    for (var d = 1960; d <= 2020; d += 10) { var o = document.createElement('option'); o.value = d; o.textContent = d + 's'; dec.appendChild(o); }
    hub.onchange = function () { S.hub = hub.value; applyFilters(); };
    dec.onchange = function () { S.dec = dec.value; applyFilters(); if (S.dec) scrollToY(yTop(Math.max(Y0, +S.dec)) - 8, true); };
    $('tl-com').onchange = function () { S.com = this.value; applyFilters(); };
    var q = $('tl-q'), qt = 0;
    q.addEventListener('input', function () { clearTimeout(qt); qt = setTimeout(function () { S.q = q.value.trim(); applyFilters(); }, 120); });
    q.addEventListener('keydown', function (ev) {
      if (ev.key !== 'Enter') return;
      ev.preventDefault(); clearTimeout(qt); S.q = q.value.trim(); applyFilters();
      var first = nodes.filter(function (n) { return n.on; })[0];
      if (first && S.q) pin({ node: first }, { scroll: true });
    });
    $('tl-reset').onclick = function (ev) {
      ev.preventDefault(); ev.stopPropagation();
      S.ment = 'veil'; S.sides = 'domain'; S.hub = S.dec = S.com = S.q = ''; FAMS.forEach(function (f) { S.fams.add(f.id); });
      hub.value = dec.value = $('tl-com').value = q.value = '';
      syncFams(); syncMent(); syncSides(); computeLayout(); place(); applyFilters(); pin(null);
    };
    S.setHub = function (v) { S.hub = v; hub.value = v; applyFilters(); };
    if (isSheet()) $('tl-controls').open = false;
  }

  // ---------- events ----------
  function bindEvents() {
    svg.addEventListener('pointerdown', function (ev) { lastPointer = ev.pointerType || 'mouse'; }, { passive: true });
    svg.addEventListener('pointerover', function (ev) {
      if (ev.pointerType === 'touch') return;
      var n = ev.target.closest('.node');
      if (n) return enter({ node: nodes[+n.dataset.n] });
      var h = ev.target.closest('.hits path');
      if (h) { var r = canvas.getBoundingClientRect(); enter({ arc: edges[+h.dataset.e], px: ev.clientX - r.left, py: ev.clientY - r.top }); }
    });
    svg.addEventListener('pointerout', function (ev) {
      if (ev.pointerType === 'touch') return;
      var from = ev.target.closest('.node, .hits path'), to = ev.relatedTarget && ev.relatedTarget.closest && ev.relatedTarget.closest('.node, .hits path');
      if (from && from !== to && !to) leave();
    });
    svg.addEventListener('click', function (ev) {
      var n = ev.target.closest('.node'), h = ev.target.closest('.hits path');
      if (n) {
        var node = nodes[+n.dataset.n];
        if (lastPointer !== 'mouse' && !(pinned && pinned.node === node)) { ev.preventDefault(); pin({ node: node }); }
        return; // mouse (or second tap): follow the link
      }
      if (h) { pin({ arc: edges[+h.dataset.e] }); return; }
      if (pinned) pin(null);
    });
    svg.addEventListener('focusin', function (ev) { var n = ev.target.closest('.node'); if (n) { pin({ node: nodes[+n.dataset.n] }); showTip({ node: nodes[+n.dataset.n] }); } });
    svg.addEventListener('focusout', function () { hideTip(); });
    desk.addEventListener('click', function (ev) {
      var t = ev.target;
      var arc = t.closest('[data-arc]'), hb = t.closest('[data-hub]'), pp = t.closest('[data-pin]'), act = t.closest('[data-act]');
      if (act) { pin(null); return; }
      if (hb) { S.setHub(hb.dataset.hub); return; }
      if (pp && !ev.metaKey && !ev.ctrlKey && byId[pp.dataset.pin] && !(pinned && pinned.node && pinned.node.id === pp.dataset.pin)) { ev.preventDefault(); pin({ node: byId[pp.dataset.pin] }, { scroll: true }); return; }
      if (arc) { var e = edges[+arc.dataset.arc]; if (!e.vis) { S.fams.add(e.fam); if (e.fam === 'ment' && S.ment === 'off') S.ment = 'veil'; applyFilters(); } pin({ arc: e }, { scroll: true }); }
    });
    desk.addEventListener('pointerover', function (ev) {
      var arc = ev.target.closest('.lk[data-arc], .ab[data-arc]');
      if (arc && !isSheet()) { var e = edges[+arc.dataset.arc]; hovered = { arc: e }; highlight(hovered); }
    });
    desk.addEventListener('pointerout', function (ev) {
      var arc = ev.target.closest('.lk[data-arc], .ab[data-arc]');
      if (arc && !(ev.relatedTarget && arc.contains(ev.relatedTarget))) { hovered = null; refocus(); }
    });
    document.addEventListener('keydown', function (ev) { if (ev.key === 'Escape') { if (pinned) pin(null); hovered = null; hideTip(); refocus(); } });
    var raf = 0;
    window.addEventListener('scroll', function () { if (!raf) raf = requestAnimationFrame(function () { raf = 0; updateRuler(); }); }, { passive: true });
    var lastW = canvas.clientWidth, rt = 0;
    window.addEventListener('resize', function () {
      clearTimeout(rt);
      rt = setTimeout(function () {
        if (canvas.clientWidth !== lastW) { lastW = canvas.clientWidth; computeLayout(); place(); refocus(); }
        buildRuler();
      }, 120);
    });
    var tg = document.querySelector('.theme-toggle');
    if (tg && !tg.dataset.bound) {
      tg.dataset.bound = '1';
      tg.addEventListener('click', function () {
        var r = document.documentElement, cur = r.getAttribute('data-theme') || (window.matchMedia('(prefers-color-scheme:dark)').matches ? 'dark' : 'light');
        var nx = cur === 'dark' ? 'light' : 'dark'; r.setAttribute('data-theme', nx);
        try { localStorage.setItem('theme', nx); } catch (e) { /* ignore */ }
      });
    }
  }

  // ---------- start ----------
  function init(G) {
    var t0 = performance.now();
    canvas = document.querySelector('.tl-canvas'); tip = $('tl-tip'); detail = $('tl-detail'); desk = $('tl-desk'); ruler = document.querySelector('.tl-ruler');
    prepare(G);
    computeLayout();
    build();
    buildControls(G);
    applyFilters();
    bindEvents();
    renderPanel(null);
    buildRuler();
    var ld = $('tl-loading'); if (ld) ld.remove();
    var h = decodeURIComponent(location.hash.slice(1));
    if (byId[h]) pin({ node: byId[h] }, { scroll: true });
    else if (/^eP-/.test(h)) { var p = h.slice(1).split('~'); var e = edges.filter(function (x) { return x.s === p[0] && x.t === p[1]; })[0]; if (e) pin({ arc: e }, { scroll: true }); }
    window.__timeline = { initMs: performance.now() - t0, nodes: nodes, edges: edges, enter: enter, leave: leave, pin: pin };
    if (/[?&]bench\b/.test(location.search)) bench();
  }

  function bench() {
    var T = window.__timeline, res = { initMs: +T.initMs.toFixed(1), elements: svg.getElementsByTagName('*').length };
    var times = [];
    for (var i = 0; i < nodes.length; i++) {
      var a = performance.now(); enter({ node: nodes[i] }); void document.body.offsetHeight; times.push(performance.now() - a);
      leave();
    }
    var arcT = [];
    for (var j = 0; j < edges.length; j += 3) {
      var b = performance.now(); enter({ arc: edges[j], px: 100, py: 100 }); void document.body.offsetHeight; arcT.push(performance.now() - b);
    }
    leave();
    function stats(x) { x = x.slice().sort(function (p, q) { return p - q; }); return { median: +x[x.length >> 1].toFixed(2), p95: +x[Math.floor(x.length * 0.95)].toFixed(2), max: +x[x.length - 1].toFixed(2) }; }
    res.hoverNode = stats(times); res.hoverArc = stats(arcT);
    var k = 0, last = 0, frames = [];
    function step(ts) {
      if (last) frames.push(ts - last); last = ts;
      enter({ node: nodes[(k * 37) % nodes.length] });
      if (++k < 240) requestAnimationFrame(step);
      else { leave(); res.frames = stats(frames); res.framesOver20ms = frames.filter(function (f) { return f > 20; }).length; done(); }
    }
    requestAnimationFrame(step);
    function done() {
      var pre = document.createElement('pre'); pre.id = 'bench'; pre.textContent = JSON.stringify(res); document.body.appendChild(pre);
      console.log('BENCH ' + JSON.stringify(res));
    }
  }

  function start() {
    if (window.GRAPH_DATA) return init(window.GRAPH_DATA);
    fetch('data/graph.json').then(function (r) { return r.json(); }).then(init).catch(function (err) {
      var ld = $('tl-loading'); if (ld) ld.textContent = 'Could not load the data (' + err.message + '). The Papers page lists every paper.';
    });
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', start); else start();
})();
