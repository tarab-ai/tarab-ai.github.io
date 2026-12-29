/* Shared page behaviour: theme toggle, KaTeX rendering, sortable and filterable tables. No dependencies. */
(function () {
  'use strict';
  var root = document.documentElement;

  /* ---- theme toggle: light / dark, remembered ---- */
  function effectiveTheme() {
    if (root.dataset.theme) return root.dataset.theme;
    return window.matchMedia && matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';
  }
  document.querySelectorAll('.theme-toggle').forEach(function (b) {
    b.title = 'Switch to ' + (effectiveTheme() === 'dark' ? 'light' : 'dark') + ' mode';
    b.addEventListener('click', function () {
      var next = effectiveTheme() === 'dark' ? 'light' : 'dark';
      root.dataset.theme = next;
      try { localStorage.setItem('theme', next); } catch (e) {}
      b.title = 'Switch to ' + (next === 'dark' ? 'light' : 'dark') + ' mode';
    });
  });

  /* ---- math: pandoc emits <span class="math inline|display">TeX</span> ---- */
  function renderMath() {
    if (window.katex) {
      document.querySelectorAll('span.math').forEach(function (el) {
        try {
          katex.render(el.textContent, el, { displayMode: el.classList.contains('display'), throwOnError: false, strict: 'ignore' });
        } catch (e) { el.classList.add('math-error'); }
      });
    }
    if (window.renderMathInElement) {
      document.querySelectorAll('.tex-auto').forEach(function (el) {
        if (el.textContent.indexOf('$') < 0) return;
        renderMathInElement(el, { delimiters: [{ left: '$$', right: '$$', display: true }, { left: '$', right: '$', display: false }],
          throwOnError: false, strict: 'ignore' });
      });
    }
  }

  /* ---- sortable tables: <th data-sort="num|text"> ---- */
  function cellKey(row, i, kind) {
    var c = row.cells[i];
    var t = c ? (c.dataset.key || c.textContent).trim() : '';
    if (kind === 'num') { var v = parseFloat(t); return isNaN(v) ? -Infinity : v; }
    return t.toLowerCase();
  }
  document.querySelectorAll('table.sortable').forEach(function (table) {
    var ths = table.tHead ? table.tHead.rows[0].cells : [];
    Array.prototype.forEach.call(ths, function (th, i) {
      var kind = th.dataset.sort;
      if (!kind) return;
      th.tabIndex = 0;
      th.setAttribute('role', 'button');
      th.classList.add('sort');
      function sort() {
        var dir = th.getAttribute('aria-sort') === 'ascending' ? -1 : 1;
        Array.prototype.forEach.call(ths, function (o) { o.removeAttribute('aria-sort'); });
        th.setAttribute('aria-sort', dir === 1 ? 'ascending' : 'descending');
        var body = table.tBodies[0];
        var rows = Array.prototype.slice.call(body.rows);
        rows.sort(function (a, b) {
          var x = cellKey(a, i, kind), y = cellKey(b, i, kind);
          return x < y ? -dir : x > y ? dir : 0;
        });
        var frag = document.createDocumentFragment();
        rows.forEach(function (r) { frag.appendChild(r); });
        body.appendChild(frag);
      }
      th.addEventListener('click', sort);
      th.addEventListener('keydown', function (e) { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); sort(); } });
    });
  });

  /* ---- filters: <div data-filters="tableId"> with controls [data-f] ---- */
  document.querySelectorAll('[data-filters]').forEach(function (box) {
    var table = document.getElementById(box.dataset.filters);
    if (!table) return;
    var rows = Array.prototype.slice.call(table.tBodies[0].rows);
    var texts = rows.map(function (r) { return r.textContent.toLowerCase(); });
    var ctrls = Array.prototype.slice.call(box.querySelectorAll('[data-f]'));
    var count = box.querySelector('.count');
    var params = new URLSearchParams(location.search);
    ctrls.forEach(function (c) {
      var v = params.get(c.dataset.f);
      if (v !== null) { if (c.type === 'checkbox') c.checked = v === '1'; else c.value = v; }
    });
    function apply() {
      var n = 0;
      rows.forEach(function (r, k) {
        var ok = ctrls.every(function (c) {
          var v = c.type === 'checkbox' ? (c.checked ? '1' : '') : c.value.trim().toLowerCase();
          if (!v) return true;
          if (c.dataset.mode === 'text') {
            return v.split(/\s+/).every(function (w) { return texts[k].indexOf(w) >= 0; });
          }
          var d = (r.dataset[c.dataset.f] || '').toLowerCase();
          return d.split(' ').indexOf(v) >= 0;
        });
        r.hidden = !ok;
        if (ok) n++;
      });
      if (count) count.textContent = n + ' of ' + rows.length;
    }
    ctrls.forEach(function (c) { c.addEventListener('input', apply); c.addEventListener('change', apply); });
    apply();
    /* a #f-NN target hidden by a filter: clear the filters */
    if (location.hash) {
      var t = document.getElementById(decodeURIComponent(location.hash.slice(1)));
      if (t && t.hidden) { ctrls.forEach(function (c) { if (c.type === 'checkbox') c.checked = false; else c.value = ''; }); apply(); t.scrollIntoView(); }
    }
  });

  /* the contents box starts closed on narrow screens */
  if (window.matchMedia && matchMedia('(max-width: 1179px)').matches) {
    document.querySelectorAll('.toc details[open]').forEach(function (d) { d.open = false; });
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', renderMath);
  else renderMath();
})();
