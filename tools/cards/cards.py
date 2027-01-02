#!/usr/bin/env python3
"""The preview images shown when a link to the site is shared: assets/images/cards/<name>.png, 1200 x 630.

Each card is the logo, a name, one sentence and the project's diagram. The diagrams are read from
index.html (Geomlib, Ron Graham, Claude in the Library) and witten/index.html (the chalk drawing), so
run this again when one of them changes. Needs Google Chrome (or CHROME=path) and Pillow.

  python3 tools/cards/cards.py [name ...]
"""
import os, pathlib, re, subprocess, sys, tempfile
from PIL import Image

W = pathlib.Path(__file__).resolve().parent.parent.parent
OUT = W / "assets/images/cards"
CHROME = os.environ.get("CHROME", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
A = (W / "assets").as_uri()

home = (W / "index.html").read_text()
witten = (W / "witten/index.html").read_text()


def small(href):
    """The small diagram next to a project on the homepage."""
    li = next(l for l in re.findall(r"<li>.*?</li>", home, re.S) if f'href="{href}"' in l)
    return re.search(r"<svg.*?</svg>", li, re.S).group(0)


chalk = (re.search(r'<svg width="0".*?</svg>', witten, re.S).group(0)
         + re.search(r'<svg class="chalk.*?</svg>', witten, re.S).group(0))

CARDS = {
    "home": ("", "An applied mathematics and machine learning lab<br>in Abu&nbsp;Dhabi",
             f'<img class="photo" src="{A}/images/zayed.webp">'),
    "witten": ("Bound states at threshold", "Eighteen papers from a reading of Edward Witten’s work", chalk),
    "geomlib": ("Geomlib", "A Lean library of geometry and analysis", small("geomlib/")),
    "rongraham": ("Reading<br>Ron Graham", "Fifty-seven years of his papers, and the connections between them", small("rongraham/")),
    "papers": ("Claude in the Library", "Mathematics papers by Claude, on topics it chose itself", small("papers.html")),
}

CSS = """
*{box-sizing:border-box}
html,body{margin:0;width:1200px;height:630px;overflow:hidden}
body{position:relative;background:#fdfdfb;color:#1a1a1a;font-family:Newsreader,Georgia,serif}
.logo{position:absolute;left:72px;top:64px;width:238px}
.text{position:absolute;left:72px;bottom:62px;width:560px}
h1{font-weight:400;font-size:76px;line-height:1.02;letter-spacing:-.01em;margin:0 0 20px;text-wrap:balance}
p{font-size:35px;line-height:1.25;margin:0;color:#55544f;text-wrap:pretty}
.fig{position:absolute;right:64px;top:0;height:630px;width:470px;display:flex;align-items:center}
.fig>svg:last-child{width:100%;height:auto;display:block}
.d{fill:#1a1a1a}.l{fill:none;stroke:#1a1a1a;stroke-width:.7}
.photo{position:absolute;right:-64px;top:0;width:700px;filter:grayscale(1);
 -webkit-mask-image:linear-gradient(90deg,transparent 0,#000 52%)}
.home .text{width:540px}.home p{font-size:44px;line-height:1.18;color:#1a1a1a}
.home .logo{width:400px}
.witten{background:#111c2b;color:#f4f0e4;font-family:"STIX Two Text",Georgia,serif}
.witten p{color:#aebbcb;font-size:33px}.witten .logo{filter:invert(1)}
.witten .text{width:530px}.witten .fig{width:530px;right:48px}
.c{fill:none;stroke:#f4f0e4;stroke-width:3.4;stroke-linecap:round;stroke-linejoin:round}
.c.h{stroke:#f0a06a}.f{fill:#f4f0e4}.f.h{fill:#f0a06a}.c.t{stroke-width:2.6}.c.dash{stroke-width:1.8}
.witten text{display:none}
.one h1{font-size:54px;line-height:1.08}
.witten.one text{display:block;font:italic 25px "STIX Two Text",serif;fill:#f4f0e4}.witten.one text.s{font-size:19px;fill:#aebbcb}.witten.one text.o{fill:#f0a06a}
.geomlib.one .fig{width:560px;right:40px}.geomlib.one h1{font-size:76px}
.map path{fill:none;stroke:#8d8b84;stroke-width:2.5}.map circle{fill:#1a1a1a}
"""


def make(name, card=None, out=OUT, cls=None):
    """One card. Pages of a single paper or a part of Geomlib pass their own (title, line, figure) and the
    class of the section they belong to ("witten one", "geomlib one")."""
    title, line, fig = card or CARDS[name]
    page = (f'<!DOCTYPE html><meta charset="utf-8"><link rel="stylesheet" href="https://fonts.googleapis.com/css2?'
            f'family=Newsreader:opsz,wght@6..72,400&family=STIX+Two+Text&display=block"><style>{CSS}</style>'
            f'<body class="{cls or name}"><div class="fig">{fig}</div><img class="logo" src="{A}/images/logo.png">'
            f'<div class="text">{f"<h1>{title}</h1>" if title else ""}<p>{line}</p></div>')
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        (t / "card.html").write_text(page)
        subprocess.run([CHROME, "--headless=new", f"--user-data-dir={t}/profile", "--hide-scrollbars", "--allow-file-access-from-files",
                        "--force-device-scale-factor=2", "--window-size=1200,630", "--virtual-time-budget=8000",
                        f"--screenshot={t}/card.png", (t / "card.html").as_uri()], check=True, capture_output=True, timeout=90)
        im = Image.open(t / "card.png").convert("RGB")
        assert im.size == (2400, 1260), im.size
        out.mkdir(parents=True, exist_ok=True)
        im.resize((1200, 630), Image.LANCZOS).save(out / f"{name}.png", optimize=True)
    print(name, (out / f"{name}.png").stat().st_size // 1024, "KB")


if __name__ == "__main__":
    for n in sys.argv[1:] or CARDS:
        make(n)
