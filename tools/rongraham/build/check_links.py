#!/usr/bin/env python3
"""Crawl tools/rongraham/site (or the given dir) and report broken internal links (files and #fragments). Stdlib only.

    python3 tools/rongraham/build/check_links.py [dir]

Checks every href/src in every .html file under dist. External links (http:, https:, mailto:)
are listed by host but not fetched. Ends with a PASS line, or lists the failures and exits 1.
"""
import collections, os, re, sys
from html.parser import HTMLParser
from urllib.parse import urlsplit, unquote

DIST = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'site'))


class Scan(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.links, self.ids = [], set()

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if a.get('id'):
            self.ids.add(a['id'])
        if tag == 'a' and a.get('name'):
            self.ids.add(a['name'])
        for k in ('href', 'src'):
            if a.get(k) is not None and not (tag == 'link' and a.get('rel') == 'preconnect'):
                self.links.append(a[k])


pages = {}
for dp, _, fs in os.walk(DIST):
    for f in fs:
        if f.endswith('.html'):
            p = os.path.join(dp, f)
            s = Scan()
            with open(p, encoding='utf-8') as fh:
                s.feed(fh.read())
            pages[os.path.normpath(p)] = s

WEBSITE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
broken = []
external = collections.Counter()
checked = 0
for p, s in pages.items():
    for href in s.links:
        u = urlsplit(href)
        if u.scheme in ('http', 'https', 'mailto') or href.startswith('//'):
            external[u.netloc or u.scheme] += 1
            continue
        if u.scheme in ('data', 'javascript'):
            continue
        checked += 1
        if u.path.startswith('/'):
            # site-absolute (the Tarab AI logo and home link): must exist in the website repo
            target = os.path.join(WEBSITE, unquote(u.path).lstrip('/'))
            if os.path.isdir(target):
                target = os.path.join(target, 'index.html')
            if not os.path.exists(target):
                broken.append((p, href, 'missing on the website'))
            continue
        target = p if not u.path else os.path.normpath(os.path.join(os.path.dirname(p), unquote(u.path)))
        if os.path.isdir(target):
            target = os.path.join(target, 'index.html')
        if not target.startswith(DIST):
            broken.append((p, href, 'outside dist'))
            continue
        if not os.path.exists(target):
            broken.append((p, href, 'missing file'))
            continue
        frag = unquote(u.fragment)
        if frag and target.endswith('.html'):
            t = pages.get(os.path.normpath(target))
            if t is not None and frag not in t.ids:
                broken.append((p, href, 'missing anchor'))

print(f'pages: {len(pages)}   internal links checked: {checked}   external links (not fetched): {sum(external.values())} '
      f'{dict(external.most_common(5))}')
if broken:
    by = collections.Counter(r for _, _, r in broken)
    print(f'FAIL: {len(broken)} broken internal links {dict(by)}')
    for p, h, r in broken[:200]:
        print(f'  {os.path.relpath(p, DIST)} -> {h}  ({r})')
    sys.exit(1)
print('PASS: no broken internal links')
