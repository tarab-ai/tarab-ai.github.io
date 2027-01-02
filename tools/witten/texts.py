"""What a person has to write for the page of each paper, used by paper.py.

short    title for previews                      lede  one sentence, plain text
fig, cap the drawing and its caption             ask   the question; src: its source, if ask is a quotation
thm      the theorem; head: another heading      after a remark below it
proved, assumed   the state in Lean              main  (file, theorem, words of the link)
modules  pattern of the Lean modules, for the count of the files of Geomlib"""
import math

import page as w


def svg(h, label, body, wide=260):
    return f'<svg class="chalk draw" viewBox="0 0 {wide} {h}" role="img" aria-label="{label}">{body}</svg>'


def line(d, cls="c", delay=0, extra=""):
    return f'<path class="{cls}" style="--d:{delay}"{extra} d="{d}"/>'


def dot(x, y, r=5, hot=False, delay=3):
    return f'<circle class="f{" h" if hot else ""}" style="--d:{delay}" cx="{x:g}" cy="{y:g}" r="{r}"/>'


def text(x, y, s, cls="", anchor="middle"):
    return f'<text{f" class={chr(34)}{cls}{chr(34)}" if cls else ""} x="{x:g}" y="{y:g}" text-anchor="{anchor}">{s}</text>'


def sub(a, b):
    return f'{a}<tspan dy="6" font-size="17">{b}</tspan>'


DASH = ' stroke-dasharray="6 7"'


def branes():
    s = "".join(line(f"M{x} 14C{x+1} 60 {x-1} 110 {x} 166", "c", i) for i, x in enumerate((112, 130, 148)))
    s += "".join(dot(x, y, 6, True, 4) for x, y in ((112, 76), (130, 92), (148, 72), (130, 64), (148, 98)))
    return svg(200, "Five points, the D0-branes, on three parallel lines, the D4-branes", s + line("M130 42C168 42 182 62 180 84C178 110 156 124 128 122C98 120 80 104 82 80C84 56 104 42 132 42", "c h t", 5)
               + text(130, 194, "N D4") + text(206, 90, "k D0", "o", "start"))


def orbits():
    s = ""
    for i, (g, n) in enumerate((("G2", 2), ("F4", 4), ("E6", 3), ("E7", 6), ("E8", 11))):
        x = 26 + 52 * i
        s += "".join(dot(x, 156 - 14 * j, 5, True, i) for j in range(n)) + text(x, 196, sub(*g)) + text(x, 144 - 14 * n, str(n), "s")
    return svg(204, "Columns of points: 2 for G2, 4 for F4, 3 for E6, 6 for E7, 11 for E8", line("M4 170C80 168 180 172 256 170", "c t") + s)


def mirror():
    s = line("M130 10C131 60 129 120 130 168", "c")
    for i, (x, y) in enumerate(((42, 44), (70, 90), (34, 132))):
        s += line(f"M{x+12} {y}H{248-x}", "c dash", i + 2, DASH) + dot(x, y, 7, True, i + 2) + f'<circle class="c" style="--d:{i+2}" cx="{260-x}" cy="{y}" r="7"/>'
    return svg(200, "Points and their mirror images on the two sides of a plane", s + text(130, 194, "O4") + text(48, 176, "D0", "o") + text(212, 176, "images", "s"))


def endwall():
    s = line("M6 150C80 148 180 152 254 150", "c") + "".join(line(f"M{x} 152L{x-11} 166", "c t", 1) for x in range(18, 256, 15))
    for k in (1, 2, 3, 4):
        x = 34 + 64 * (k - 1)
        s += "".join(dot(x, 138 - 17 * j, 6, False, k) for j in range(k)) + text(x, 122 - 17 * k, "128" if k % 2 else "120", "o")
    return svg(200, "One, two, three and four D0-branes at the wall, with 128, 120, 128 and 120 states", s + text(130, 194, "the wall", "s"))


def roots():
    s = ""
    for i in range(12):
        a, r = math.radians(30 * i), 62 if i % 2 == 0 else 98
        if i % 2 == 0: r = 56
        x, y = 130 + r * math.cos(a), 110 - r * math.sin(a)
        hot = i == 1
        s += line(f"M130 110L{x:.0f} {y:.0f}", "c h" if hot else "c" if i % 2 else "c t", i // 3) + dot(x, y, 5 if hot else 3.5, hot, i // 3)
    return svg(220, "The twelve roots of G2, one of them marked", s + text(228, 56, "α", "o"))


def hitchin(singular=False):
    s = line("M20 158C20 140 76 132 130 132C186 132 240 141 240 158C240 176 184 184 130 184C74 184 20 175 20 158", "c")
    for i, x in enumerate((62, 198) if singular else (62, 130, 198)):
        s += line(f"M{x-24} 62C{x-24} 40 {x+24} 40 {x+24} 62C{x+24} 86 {x-24} 86 {x-24} 62M{x-10} 61C{x-4} 67 {x+4} 67 {x+10} 60", "c", i + 1)
        s += line(f"M{x} 86V150", "c dash", i + 2, DASH) + dot(x, 158, 3.5, False, i + 2)
    if singular:
        s += line("M108 34C120 52 126 58 130 62C134 58 140 52 152 34M108 92C118 74 126 66 130 62C136 68 142 74 152 92", "c", 3) + line("M130 92V150", "c dash", 4, DASH) + dot(130, 158, 3.5, False, 4) + dot(130, 62, 6, True, 5)
    return svg(200, "Tori over the points of a base" + (", and one fibre with a singular point" if singular else ""), s + text(250, 196, "B", "", "end") + text(20, 116, "M", "", "start"))


def sphere():
    s = line("M130 16C176 16 212 52 212 98C212 144 176 180 130 180C84 180 48 144 48 98C48 52 84 15 131 16", "c")
    for i, (x, y) in enumerate(((100, 58), (162, 64), (180, 112), (126, 146), (80, 110))):
        s += line(f"M{x-7} {y-7}L{x+7} {y+7}M{x+7} {y-7}L{x-7} {y+7}", "c h", i + 2)
    return svg(200, "A sphere with five marked points", s + text(131, 110, "11"))


def wall():
    s = line("M10 40C90 38 170 42 250 40", "c dash", 0, DASH) + line("M10 150C90 148 170 152 250 150", "c dash", 1, DASH)
    s += line("M10 147C70 144 104 136 130 95C156 54 190 46 250 43", "c h", 2, "") + line("M130 84C137 84 140 89 140 95C140 102 136 106 130 106C124 106 120 102 120 95C120 89 124 84 131 84", "c", 4)
    return svg(190, "A curve that goes from one level, the first vacuum, to another, with a circle in the middle", s + text(22, 30, sub("Σ", "+"), "", "start") + text(238, 180, sub("Σ", "−"), "", "end"))


def vacua():
    p = [(130 + 80 * math.sin(2 * math.pi * i / 5), 104 - 80 * math.cos(2 * math.pi * i / 5)) for i in range(5)]
    s = line("M130 24C176 24 210 60 210 104C210 148 176 184 130 184C84 184 50 148 50 104C50 60 84 24 131 24", "c t")
    s += line(f"M{p[0][0]:.0f} {p[0][1]:.0f}L{p[2][0]:.0f} {p[2][1]:.0f}", "c h", 3) + line(f"M{p[0][0]:.0f} {p[0][1]:.0f}L{p[1][0]:.0f} {p[1][1]:.0f}", "c dash", 2, DASH)
    return svg(204, "Five vacua on a circle; a wall joins two that are two steps apart", s + "".join(dot(x, y, 6, i in (0, 2), 2) for i, (x, y) in enumerate(p)))


def rotation():
    s = ""
    for i in range(5):
        a = math.radians(76 - 72 * i)
        x, y = 118 + 50 * math.cos(a), 104 - 50 * math.sin(a)
        s += line(f"M{x:.0f} {y:.0f}H240", "c h" if i == 0 else "c t", i) + dot(x, y, 6, i == 0, 1)
    s += line("M54 158C18 118 26 60 72 36M57 35L74 35L70 52", "c", 5)
    return svg(200, "Five points on a circle, a horizontal ray from each, and an arrow for the rotation", s)


def proton():
    X = lambda t: 14 + 27 * t
    s = line("M8 100C90 98 170 102 252 100M242 92L254 100L243 109", "c") + "".join(line(f"M{X(t):g} 94V106", "c t", 1) for t in (0, 2, 4, 6, 8))
    s += "".join(text(X(t), 128, str(t), "s") for t in (0, 2, 4, 6, 8))
    s += line(f"M{X(2.4):g} 100V64", "c", 2) + line(f"M{X(7.8):g} 100V64", "c dash", 3, DASH) + line(f"M{X(5):g} 100V36", "c h", 4) + dot(X(5), 100, 6, True, 4)
    return svg(166, "A time axis: present limit 2.4, this estimate 5, reach of Hyper-Kamiokande 7.8, in units of 10 to the 34 years",
               s + text(X(2.4), 54, "limit", "s") + text(X(5), 26, "estimate", "o") + text(X(7.8), 54, "Hyper-K", "s") + text(252, 158, "10³⁴ years", "s", "end"))


def hole():
    X, Y = lambda t: 30 + 245 * (t - .2), lambda y: 20 - 8.6 * (y + 2)
    s = line(f"M30 12V172C100 170 170 174 252 172", "c t")
    f = lambda t: -12.37538 + 13.7249 * t ** 1.2 - 5.40 * t ** 1.8
    s += line("M" + "L".join(f"{X(t/100):.1f} {Y(f(t/100)):.1f}" for t in range(20, 94, 3)), "c h", 1)
    for i, l in enumerate((w.CLONE / "papers/d0-black-hole/data.txt").read_text().splitlines()[1:]):
        t, y, e = map(float, l.split())
        s += line(f"M{X(t):.1f} {Y(y-e):.1f}V{Y(y+e):.1f}", "c t", i // 2 + 1) + dot(X(t), Y(y), 4, False, i // 2 + 1)
    return svg(200, "The simulation points with their errors and the curve calculated from gravity", s + text(250, 196, "T", "", "end") + text(22, 24, "y", "", "end"))


Q = lambda who, arx, where: f'{who}, <a href="https://arxiv.org/abs/{arx}">{arx}</a>, {where}' if where else f'{who}, <a href="https://arxiv.org/abs/{arx}">{arx}</a>'

TEXT = {
 "no-bound-states": {
  "short": "No zero-energy bound state with four or eight supercharges",
  "lede": "Witten left this question open in 1995. The answer is that there is none.",
  "fig": w.FIG["qm"],
  "cap": "The idea of the proof. With a mass, every ground state has a charge $S$ of at least the rank of the group. A bound state without mass could be chosen with $S\\le0$.",
  "ask": "… the question – which will not be addressed here – of whether there are bound states at threshold in the dimensional reduction to $0+1$ dimensions of four-dimensional $N=1$ super Yang-Mills theory with gauge group $SU(n)$.",
  "src": 'E. Witten, Bound states of strings and <i>p</i>-branes (1995), <a href="https://arxiv.org/abs/hep-th/9510135">hep-th/9510135</a>, p. 16',
  "thm": "Let $\\mathfrak g\\ne0$ be a compact semisimple Lie algebra. Reduce super Yang–Mills theory with the gauge algebra $\\mathfrak g$ from four or from six dimensions to quantum mechanics, and let $K_3(\\mathfrak g)$ and $K_5(\\mathfrak g)$ be the spaces of gauge-invariant normalisable states of energy zero. Then $$K_3(\\mathfrak g)=0,\\qquad K_5(\\mathfrak g)=0.$$",
  "after": "Only energy zero is excluded, not eigenvalues inside the continuous spectrum.",
  "proved": "The algebra of the supercharges. At every vacuum a massive ground state has $S\\ge\\operatorname{rank}\\mathfrak g$. The theorem itself, by induction on the dimension of $\\mathfrak g$, from the three assumptions.",
  "assumed": "With a mass the spectrum is discrete (Lemma 4.2). The index is $0$ where $S\\le0$ (Proposition 4.3). No norm is lost at infinity (Propositions 4.10 and 4.14).",
  "main": ("lean/d0d4/LeanD0D4/MainFewer.lean", "", "The main theorem in Lean"),
  "modules": r"LeanD0D4\.(Fewer|MainFewer|FreeCharge|VacuumOperators)",
 },
 "one-bound-state": {
  "short": "Exactly one bound state of k D0-branes on N D4-branes",
  "lede": "M-theory needs one such state for every k and every N. It exists, and there is no second one.",
  "fig": branes(), "cap": "$k$ D0-branes on $N$ coincident D4-branes. In M-theory the state is the $k$-th momentum mode of the centre of mass of $N$ M5-branes.",
  "ask": "In M-theory the charge of D0-branes is momentum around a circle. So $N$ M5-branes on the circle must give one state at threshold for each number $k$ of momentum units. Does the quantum mechanics of $k$ D0-branes on $N$ D4-branes have this state, and no other? Rozali stated it as two conjectures, for $N=1$ and for $N\\ge2$.",
  "thm": "(a) For all $N\\ge1$ and $k\\ge1$ the relative model of $k$ D0-branes on $N$ coincident D4-branes has exactly one normalisable state of energy zero: $$\\dim K(k,N)=1.$$ (b) For $k\\ge2$ the $SU(k)$ model with sixteen supercharges has exactly one normalisable state of energy zero.",
  "after": "The state is even and invariant under all rotations, and in (a) under the flavour group $PU(N)$. Part (b) was first proved in a preprint of OpenAI (24 September 2026); this is a second proof.",
  "proved": "The algebra of the supercharges and the rotations. The lower bound that compares the massive with the massless model (Theorem 4.2). The count of the zeros of the potential that gives the index. The theorem from the four assumptions.",
  "assumed": "With a mass the spectrum is discrete (Lemma 4.1). The index localises at the zeros of the potential (Theorem 5.1). The trial states, and that no norm is lost at infinity (Theorem 9.1).",
  "main": ("lean/d0d4/LeanD0D4/MainM5.lean", "theorem_1_1", "Theorem 1.1 in Lean"),
  "modules": r"LeanD0D4\.MainM5$|LeanCounts\.M5",
 },
 "bound-states-groups": {
  "short": "Bound states with sixteen supercharges, for every gauge group",
  "lede": "There is one state for each distinguished nilpotent orbit, as Kac and Smilga predicted.",
  "fig": orbits(), "cap": "The number of bound states for the exceptional groups.",
  "ask": "Reduce super Yang–Mills theory from ten dimensions to quantum mechanics. For $SU(N)$ there is one bound state at threshold. How many are there for the other gauge groups? Kac and Smilga counted the vacua of a mass deformation and conjectured the answer.",
  "thm": "Let $\\mathfrak g$ be a compact simple Lie algebra, and $K(\\mathfrak g)$ the space of the normalisable gauge-invariant states of energy zero with sixteen supercharges. Then $$\\dim K(\\mathfrak g)=\\#\\{\\text{distinguished nilpotent orbits of }\\mathfrak g\\}.$$",
  "after": "For $su(N)$ the number is $1$. For $so(N)$ it is the number of partitions of $N$ into distinct odd parts, for $sp(2n)$ that of $2n$ into distinct even parts. All states are even and invariant under $Spin(9)$.",
  "proved": "The algebra of the supercharges. The count: the zeros that contribute to the index correspond to the distinguished orbits. The numbers $2,4,3,6,11$ for the exceptional groups, as numbers of gradings. The theorem from the three assumptions.",
  "assumed": "With a mass the spectrum is discrete, and no norm is lost at infinity (Proposition 2.1). The index localises at the zeros of the potential (Propositions 2.1 and 3.1).",
  "main": ("lean/d0d4/LeanD0D4/MainGroups.lean", "finrank_grZero_eq_card_distinguished", "Theorem 1.1 in Lean"),
  "modules": r"LeanD0D4\.MainGroups$|LeanCounts\.Groups",
 },
 "orientifold": {
  "short": "Bound states of D0-branes at an orientifold plane",
  "lede": "None or one: the number of bound states for all four types of the plane.",
  "fig": mirror(), "cap": "D0-branes at an orientifold four-plane, with their mirror images.",
  "ask": "An orientifold four-plane with D4-branes on it lifts to M5-branes in M-theory. Where there is a free tensor multiplet on the circle, it must give bound states of D0-branes at threshold. Are they there, and are there no others?",
  "thm": "Let $K$ be the space of the normalisable states of energy zero. Its dimension is</p><table class='dims'><tr><td>$Sp(k)$</td><td>$M=0,1$ or $M\\ge4$ even</td><td>$0$</td></tr><tr><td>$Sp(k)$</td><td>$M=2$</td><td>$1$</td></tr><tr><td>$Sp(k)$</td><td>$M\\ge3$ odd</td><td>$1$ for $k$ odd, $0$ for $k$ even</td></tr><tr><td>$O(k)_+$</td><td>$N=0$</td><td>$1$ for $k$ odd, $0$ for $k$ even</td></tr><tr><td>$O(k)_+$</td><td>$N\\ge1$</td><td>$0$</td></tr><tr><td>$O(k)_-$</td><td>$N\\ge0$</td><td>$1$ for $k=2,6,10,\\dots$, otherwise $0$</td></tr></table><p>",
  "after": "The groups are those on the D0-branes. On the D4-branes the group is $SO(M)$ in the first three lines and $Sp(N)$ in the others. All states are even and invariant under the rotations and the flavour group.",
  "proved": "The algebra of the supercharges. The table of the indices (Theorem 4.1), from the zeros of the potential and their weights. The theorem for both families of groups from the four assumptions.",
  "assumed": "With a mass the spectrum is discrete. The index localises at the zeros of the potential. The trial states, and that no norm is lost at infinity.",
  "main": ("lean/d0d4/LeanD0D4/MainOrientifold.lean", "theorem_1_1_Sp", "Theorem 1.1 in Lean"),
  "modules": r"LeanD0D4\.MainOrientifold$|LeanCounts\.Orientifold",
 },
 "e8-wall": {
  "short": "The E₈ gauge multiplet from D0-branes at the end of the world",
  "lede": "128 states for an odd number of D0-branes, 120 for an even number: together the E₈ of Hořava and Witten.",
  "fig": endwall(), "cap": "The states of $k$ D0-branes at the wall with eight D8-branes, for $k=1,2,3,4$.",
  "ask": "… but this fact is hard to establish independently.",
  "src": Q("C. Bachas, M. B. Green, A. Schwimmer, (8,0) quantum mechanics and symmetry enhancement in type I′ superstrings (1997)", "hep-th/9712086", "on the bound states that duality predicts for two D0-branes"),
  "thm": "Let $K(k,N_f)$ be the space of the normalisable states of energy zero of $k$ D0-branes at the wall with $N_f$ D8-branes. For eight D8-branes it is, as a representation of $Spin(16)$, $$K(k,8)=\\begin{cases}\\mathbf{128}&k\\text{ odd}\\\\\\mathbf{120}&k\\text{ even.}\\end{cases}$$",
  "after": "For $N_f\\le7$ the space $K(1,N_f)$ is a half-spinor representation of dimension $2^{N_f-1}$, $K(2,7)=\\mathbf{14}$, $K(2,6)=\\mathbf1$, and all others are $0$. All states are invariant under the rotations along the wall.",
  "proved": "The algebra of the supercharges and the invariance under rotations. The count of the representations in the index. The theorem from the assumptions; the representations are given by their highest weights.",
  "assumed": "With a mass the spectrum is discrete (Lemma 2.3). The index localises at the zeros of the potential (Theorem 3.1). No norm is lost at infinity (Theorem 8.1).",
  "main": ("lean/d0d4/LeanD0D4/MainWall.lean", "theorem_1_1_wall", "Theorem 1.1 in Lean"),
  "modules": r"LeanD0D4\.MainWall$|LeanCounts\.Wall",
 },
 "sen": {
  "short": "Sen’s conjecture on the monopole moduli spaces",
  "lede": "k monopoles with electric charge l have exactly one bound state if k and l have no common factor, and none otherwise.",
  "fig": w.FIG["moduli"], "cap": "Two clusters of monopoles at a large distance $s$. The proof compares the moduli space at infinity with such products.",
  "ask": "In 1994 Sen derived from S-duality that the W boson has partners with every coprime pair of magnetic charge $k$ and electric charge $l$. Each must be a square-integrable harmonic form on the moduli space of $k$ monopoles. He found the form for $k=2$. Is there exactly one for every coprime pair?",
  "thm": "Let $k\\ge2$, and let $\\mathcal H^q_{k,l}$ be the space of the $L^2$ harmonic $q$-forms with electric charge $l$ on the centred moduli space of $k$ monopoles. Then $$\\dim\\mathcal H^{2k-2}_{k,l}=\\begin{cases}1&\\gcd(k,l)=1\\\\0&\\gcd(k,l)>1,\\end{cases}$$ and $\\mathcal H^q_{k,l}=0$ for $q\\ne2k-2$.",
  "after": "",
  "proved": "Sen’s conjecture from the form of Theorem 5.2 (b). The step of the induction that constructs this form, from its inputs. Hodge theory on complete manifolds, which both use, is proved in Geomlib.",
  "assumed": "The geometry of the moduli space at infinity: the inputs of Theorem 5.2. Not in Lean: the gluing of Theorem 4.1, several lemmas and the induction on $k$.",
  "main": ("lean/bridge/LeanBridge/SenScale.lean", "sen_of_inputs", "Sen’s conjecture from the inputs, in Lean"),
  "modules": r"LeanBridge\.(Sen|SenScale|KunnethSen|Support|FreeStates|PermInvariants)$",
 },
 "sen-groups": {
  "short": "Sen’s conjecture for every compact simple group",
  "lede": "One bound state for each root and each coprime pair of charges, and no others.",
  "fig": roots(), "cap": "The roots of $G_2$. For each positive root $\\alpha$ there is one bound state with magnetic charge $k\\alpha^\\vee$ and electric charge $l\\alpha$, for coprime $k,l$.",
  "ask": "… an explicit verification of this seems a difficult undertaking at present since the moduli spaces are not known.",
  "src": Q("J. P. Gauntlett, D. A. Lowe, Dyons and S-duality in N=4 supersymmetric gauge theory (1996)", "hep-th/9601085", ""),
  "thm": "Let $G$ be a compact simple simply connected group, broken to its maximal torus. Let $\\mathcal H(m,e)$ be the space of the $L^2$ harmonic forms with magnetic charge $m\\ne0$ and electric charge $e$. Then $$\\dim\\mathcal H(m,e)=1\\quad\\text{for }(m,e)=(k\\alpha^\\vee,l\\alpha)$$ with a positive root $\\alpha$, $k\\ge1$ and $\\gcd(k,l)=1$, and $\\mathcal H(m,e)=0$ in all other cases.",
  "after": "The form has the middle degree. The breaking to the maximal torus means a regular Higgs field at infinity.",
  "proved": "Theorem 1.1 from its inputs, by induction on the magnetic charge, and Corollary 6.5.",
  "assumed": "That the centre acts trivially, the geometry at infinity (Theorem 5.3 (a), Lemmas 5.10, 6.2, 6.7, Proposition 6.4), and quoted theorems of Donaldson and of Mendizabal.",
  "main": ("lean/bridge/LeanBridge/SenGroups.lean", "theorem_1_1", "Theorem 1.1 in Lean"),
  "modules": r"LeanBridge\.SenGroups$",
 },
 "hausel-all": {
  "short": "Hausel’s conjecture: no harmonic forms on the Hitchin moduli space",
  "lede": "For rank two and odd degree, in every genus, every square-integrable harmonic form on the moduli space is zero.",
  "fig": hitchin(), "cap": "Hitchin’s map: the moduli space $M$ is a family of tori over a vector space $B$. Where the tori degenerate, the metric at infinity is difficult.",
  "ask": "There are no non-trivial $L^2$ harmonic forms on Hitchin’s moduli space of Higgs bundles.",
  "src": Q("T. Hausel, Vanishing of intersection numbers on the moduli space of Higgs bundles (1998)", "math/9805071", "Conjecture 1"),
  "thm": "Let $C$ be a closed Riemann surface of genus $\\gamma\\ge2$, and $M$ the moduli space of stable Higgs bundles on $C$ of rank $2$ with a fixed determinant of odd degree, with Hitchin’s metric. Then $$\\mathcal H_{L^2}(M)=0:$$ every $L^2$ harmonic form on $M$ is $0$.",
  "after": "",
  "proved": "The conjecture from the bounded primitives of Theorem 21.1 and theorems of Hitchin and Hausel. Theorem 19.1, the induction over the strata, from ten inputs. Hodge theory on complete manifolds, in Geomlib.",
  "assumed": "The estimates of the metric at infinity. Hitchin’s theorem on the degree and the type of the forms, and Hausel’s theorem that $H_c^*(M)\\to H^*(M)$ is $0$.",
  "main": ("lean/bridge/LeanBridge/HauselOdd.lean", "hausel_odd", "The conjecture in Lean, from its inputs"),
  "modules": r"LeanBridge\.(HauselOdd|Induction\.Main|GridMain|Collation|HalfSpaceContraction)$",
 },
 "hausel-even": {
  "short": "Hausel’s conjecture in even degree",
  "lede": "In even degree the moduli space is singular. On its regular part every closed and coclosed square-integrable form is zero.",
  "fig": hitchin(True), "cap": "In even degree the moduli space has singular points, and the metric on the regular part is not complete.",
  "ask": "Hausel stated his conjecture of 1998 for odd degree, where the moduli space is smooth and the metric complete. In even degree the space has singularities. Is there still no $L^2$ harmonic form?",
  "thm": "Let the genus be at least $2$ and the degree even, and let $M^{\\mathrm{reg}}$ be the regular part of the moduli space of Higgs bundles of rank $2$ with fixed determinant. For an $L^2$ form $\\alpha$ on $M^{\\mathrm{reg}}$ $$d\\alpha=0,\\ d^*\\alpha=0\\quad\\Longrightarrow\\quad\\alpha=0.$$",
  "after": "So the reduced $L^2$ cohomology of $M^{\\mathrm{reg}}$ is $0$.",
  "proved": "The theorem from its inputs, and the corollary on reduced $L^2$ cohomology. The calculus of $L^2$ forms on a space with singularities.",
  "assumed": "Propositions 3.3 (a), 5.6 and 9.3, which are the estimates of the metric; the decomposition theorem; that classes are constant along the rays.",
  "main": ("lean/bridge/LeanBridge/SingularEven.lean", "hausel_even", "Theorem 1.1 in Lean, from its inputs"),
  "modules": r"LeanBridge\.(SingularEven|Reduced)$",
 },
 "hausel": {
  "short": "Hitchin’s metric at infinity and the L² harmonic forms",
  "lede": "No harmonic forms for genus two; for the sphere with five and six marked points, spaces of dimension 11 and 26.",
  "fig": sphere(), "cap": "A sphere with five marked points. The $L^2$ harmonic forms on its moduli space have dimension $11$; for six points it is $26$.",
  "ask": "Hausel conjectured in 1998 that Hitchin’s moduli spaces carry no $L^2$ harmonic form. With marked points the cohomology allows some. Are the harmonic forms exactly those that the cohomology predicts? To answer this one has to know Hitchin’s metric on the whole end of the space.",
  "thm": "(a) For a closed Riemann surface of genus $2$, rank $2$ and a fixed determinant of odd degree, every $L^2$ harmonic form on $M$ is $0$. (b) For the sphere with $n=5$ or $6$ parabolic points and generic weights $$\\mathcal H_{L^2}(M)\\cong\\operatorname{im}\\bigl(H^{2n-6}_c(M)\\to H^{2n-6}(M)\\bigr),$$ with the dimensions $11$ and $26$.",
  "after": "A third theorem gives Hitchin’s metric on the whole end of $M$, up to a factor $1+o(1)$, also near the singular fibres.",
  "proved": "Theorem 3.3 and Proposition 3.1: if two conditions on the end of $M$ hold, the $L^2$ harmonic forms are the image of $H_c$ in $H$.",
  "assumed": "The two conditions (S1) and (S2), which follow from the theorem on the metric. Hitchin’s theorem $*\\omega=(-1)^N\\omega$. That the cohomology has finite dimension.",
  "main": ("lean/bridge/LeanBridge/Scheme.lean", "theorem_3_3", "Theorem 3.3 in Lean"),
  "modules": r"LeanBridge\.Scheme",
 },
 "domain-wall": {
  "short": "The domain wall of MQCD exists",
  "lede": "The supersymmetric three-cycle between two opposite vacua, which Witten described in 1997, exists for every radius of the circle.",
  "fig": wall(), "cap": "The wall goes from one vacuum $\\Sigma_+$ to the other, $\\Sigma_-$. The group $U(1)$ turns it about a core circle.",
  "ask": "(But we do not actually prove the existence of such a cycle obeying the appropriate boundary conditions.)",
  "src": Q("E. Witten, Branes and the dynamics of QCD (1997)", "hep-th/9706109", "p. 2"),
  "thm": "Let $n=2k$ be even, and let $a>0$ be the scale of the circle. There is a $U(1)$-invariant three-fold $S$, calibrated by the associative form, with $$S\\to\\mathbb R\\times\\Sigma_\\pm\\qquad(x\\to\\pm\\infty),$$ where $\\Sigma_+$ and $\\Sigma_-$ are two opposite vacua. It is the image of a real-analytic immersion of $S^1\\times\\mathbb R^2$. For $n=2$ it is embedded.",
  "after": "Among the walls of this form with the same behaviour at the ends it is the only one, up to translation in $x$.",
  "proved": "Lemmas 3.2, 3.3 and 3.4, the bounds for the approximate solutions. The comparison theorem for the Monge–Ampère equation.",
  "assumed": "The approximate solutions of Lemma 3.1. Not in Lean: the passage to the limit, and so the existence theorem itself.",
  "main": ("lean/walls/LeanWalls/DomainWall/Bound.lean", "lemma_3_2", "Lemma 3.2 in Lean"),
  "modules": r"LeanWalls\.(DomainWall|MongeAmpere)",
 },
 "walls-any-two": {
  "short": "Domain walls between any two vacua of MQCD",
  "lede": "The three-cycle exists for any two of the n vacua, at every radius of the circle.",
  "fig": vacua(), "cap": "Five vacua, and a wall between two that are $k=2$ steps apart. This is the first case in which the wall is singular along its core.",
  "ask": "… at present we do not have a rigorous existence proof for a BPS-saturated domain wall in MQCD.",
  "src": Q("V. S. Kaplunovsky, J. Sonnenschein, S. Yankielowicz, Domain walls in supersymmetric Yang–Mills theories (1998)", "hep-th/9811195", ""),
  "thm": "Let $n\\ge2$, $0\\lt k\\lt n$ and $a>0$. Between two vacua that are $k$ steps apart there is a calibrated $U(1)$-invariant three-fold, with one core circle. Its tension for each unit of angle is $$T\\le2a\\sin\\frac{\\pi k}n.$$",
  "after": "For adjacent vacua it is a smooth, embedded solid torus. If $k$ divides $n$ it is a smooth immersion. If neither $k$ nor $n-k$ divides $n$, it is singular along the core; the first case is $n=5$, $k=2$.",
  "proved": "Lemma 2.1, the bounds for solutions. Theorem 3.1, the existence of a solution on a strip of finite width, by a degree argument, from the assumptions.",
  "assumed": "Smoothness and the Fredholm property of the equation, Lemmas 3.2, 3.3 and 3.4, and regularity. Not in Lean: the limit of infinite width.",
  "main": ("lean/walls/LeanWalls/AnyTwo/Existence.lean", "theorem_3_1", "Theorem 3.1 in Lean"),
  "modules": r"LeanWalls\.AnyTwo",
 },
 "junction": {
  "short": "The junction of three domain walls",
  "lede": "It cannot be smooth. For every large radius there is one with exactly one singular circle.",
  "fig": w.FIG["walls"], "cap": "Three walls that meet. The circle at the centre is the only singular orbit of the group $U(1)$.",
  "ask": "Gauntlett, Gibbons and Townsend showed in 2000 that a junction of walls in MQCD is a Cayley four-fold, and left the construction open. Does the junction of the three walls for $n=3$ exist?",
  "thm": "Let $n=3$. (1) There is no smooth circle-invariant junction of three walls. (2) There is a number $a_0$ such that for every $a\\ge a_0$ there is a circle-invariant Cayley four-fold $S_a$ with exactly one singular orbit. Its tangent cone there is $$C_{HL}\\times\\mathbb R,$$ the cone of Harvey and Lawson times a line.",
  "after": "Part (1) excludes a junction that tends to three walls with one core each and is an immersion everywhere. In (2) the local model at the singular orbit comes from a computer-assisted proof with rigorous error bounds.",
  "proved": "Theorem 1.2 (a), (b), (c) from its inputs. Theorem 5.8, the local model near the singular orbit, from Theorem 4.8 and the numbers.",
  "assumed": "Theorem 4.8, Proposition 5.6, Lemma 5.7, a regularity theorem, Proposition 11.1, Theorem 12.1. Not in Lean: Theorem 1.1 and the numerical part with its error bounds.",
  "main": ("lean/walls/LeanWalls/Junction/Cayley.lean", "theorem_1_2", "Theorem 1.2 in Lean"),
  "modules": r"LeanWalls\.Junction",
 },
 "thimbles": {
  "short": "Three statements from the algebra of the infrared",
  "lede": "Gaiotto, Moore and Witten conjectured that a rotation interface to the power N+1 is a degree shift by two. It is, for every N.",
  "fig": rotation(), "cap": "The vacua of the theory with $N=5$, with their thimbles. The interface turns the picture by $2\\pi/N$.",
  "ask": "… we conjecture that for all $N$, $(\\mathfrak I^{+-+})^{(N+1)}$ is homotopy equivalent to the isomorphism Interface given by a degree shift of $2$.",
  "src": Q("D. Gaiotto, G. W. Moore, E. Witten, Algebra of the infrared (2015)", "1506.04087", "p. 182"),
  "thm": "For every $N\\ge2$ the rotation interface of the theory $\\mathcal T^N$ satisfies $$(\\mathfrak I^{+-+})^{N+1}\\simeq\\mathfrak{Id}\\,[2].$$",
  "after": "This uses the composition rules for interfaces, for which Gaiotto, Moore and Witten sketch the proofs. The paper also proves two other statements of theirs on theories with $SU(N)$ symmetry: the morphisms between thimbles are symmetric powers, hooks and ribbons, and the thimbles generate the derived category of $\\mathbb P^{N-1}$.",
  "proved": "Theorem 1, the cohomology of the complexes, with nothing assumed. The passage from the webs to the complexes. Theorem 3, from the rules for interfaces.",
  "assumed": "For Theorem 3: the category of interfaces with its composition rules, and that the rotation interface is invertible.",
  "main": ("lean/thimbles/ThimblesRot/Theorem3.lean", "theorem_three", "Theorem 3 in Lean"),
  "modules": None,
 },
 "note-2I-E8": {
  "page": "e8-homomorphisms",
  "short": "139 homomorphisms from SL(2,5) to E₈",
  "lede": "The published lists have 135 classes of homomorphisms and 137 six-dimensional theories. There are 139 of each.",
  "fig": w.FIG["other"], "cap": "The Dynkin diagram of $E_8$.",
  "ask": "… are not sure what accounts for this discrepancy.",
  "src": Q("D. D. Frey, T. Rudelius, 6D SCFTs and the classification of homomorphisms Γ<sub>ADE</sub> → E<sub>8</sub> (2018)", "1811.04921", "on the numbers 135 and 137"),
  "thm": "Up to conjugation there are $$\\#\\operatorname{Hom}(SL(2,5),E_8(\\mathbb C))/\\!\\sim\\;=139.$$ Exactly $16$ of these classes have a centraliser of rank one. In all of these it has dimension $3$ and type $A_1$.",
  "after": "The computer search for theories, done in two ways, gives $139$ diagrams of curves, two of them new. The two lists match.",
  "proved": "At least $16$ classes of rank one, with nothing assumed. Exactly $16$, and exactly $139$, from the assumptions.",
  "assumed": "Lemma 1 and the structure of the Levi subgroups of $E_8$. Two counts of Lusztig, for $E_6$ and $E_7$. The search for the theories is a computer calculation, not in Lean.",
  "main": ("lean/counts/LeanCountsE8/Sum139.lean", "exactly_139", "Theorem 2 in Lean"),
  "modules": r"LeanCountsE8\.",
 },
 "hidden-dimensions": {
  "short": "One limit for the hidden dimensions",
  "lede": "How heavy can the lightest particle from hidden dimensions be? The mass times the size has an upper limit, and on flat tori the question is that of packing spheres.",
  "fig": w.FIG["mtheory"], "cap": "On flat tori the lowest mass times the size is large when the dual lattice packs spheres densely. In the plane the best packing is this one.",
  "ask": "Hidden dimensions on a closed manifold $M$ give massive particles in our space. The lowest mass is $\\sqrt{\\lambda_1}$, from the first eigenvalue of the Laplacian on $M$. If $M$ is small, the mass is large. How large can the mass times the size be?",
  "thm": "Let $M$ be a closed connected manifold of dimension $n$ with $\\operatorname{Ric}\\ge0$ and volume $V$, and let $j_n$ be the first positive zero of the Bessel function $J_{n/2}$ and $\\omega_n$ the volume of the unit ball. Then $$\\sqrt{\\lambda_1}\\;V^{1/n}\\le j_n\\,\\omega_n^{1/n}.$$",
  "after": "For $n=7$, the case of M-theory, the limit is $8.7235$; the best space known, the torus of the lattice $E_7$, has $8.4565$. For flat orbifolds the limit is $2\\pi\\sqrt2$ in dimension $8$, reached only by $E_8$, and $4\\pi$ in dimension $24$, reached only by the Leech lattice. For Ricci-flat $7$-manifolds it is $8.72345852$.",
  "proved": "The limit for $\\operatorname{Ric}\\ge0$ and the better one for Ricci-flat $7$-manifolds, with nothing assumed. The bound of Cohn and Elkies for flat orbifolds. The comparison theorems of Riemannian geometry, in Geomlib.",
  "assumed": "For dimensions $8$ and $24$: the functions of Viazovska and of Cohn, Kumar, Miller, Radchenko and Viazovska. For singular limits: theorems of Colding, of Cheeger and Colding, and others. Section 12 of the paper lists them.",
  "main": ("lean/hidden-dimensions/LeanHidden/Manifold.lean", "theorem_2_1", "Theorem 2.1 in Lean"),
  "modules": r"LeanHidden\.",
 },
 "proton-decay": {
  "short": "The lifetime of the proton in M-theory",
  "lede": "An estimate for manifolds of G₂ holonomy: about 5·10³⁴ years, if the superpartners weigh 3 TeV. The present limit is 2.4·10³⁴ years.",
  "fig": proton(), "cap": "The lifetime for $p\\to\\pi^0e^+$. Hyper-Kamiokande expects to reach $7.8\\cdot10^{34}$ years in ten years.",
  "ask": "Friedmann and Witten showed in 2002 how the proton decays in M-theory on a manifold of $G_2$ holonomy. Their rate contains one unknown number $C$. How large is it, and what does it say about the lifetime?",
  "head": "The result",
  "thm": "The lifetime is proportional to $M_G^4/C^2$. At the conical point we estimate $C\\approx0.5$, between $0.3$ and $0.8$ over the assumptions. With superpartners at $3$ TeV and $L=8$ this gives $$\\tau(p\\to\\pi^0e^+)\\approx5\\cdot10^{34}\\text{ years.}$$",
  "after": "Proved: with the mass relations of $SU(5)$, $N$ multiplets lower the leading rate by at most the factor $N^2$; without them there is no lower bound. For the cone on $\\mathbb{CP}^3$ with one charged field $C\\ge0.188$, under two stated assumptions.",
  "proved": "The theorems on the flavour structure and on split families. The scale at one loop. The bound $C\\ge0.188$ from the two assumptions. That the same route gives no lower bound for the $\\mathbf{10}$ of $SU(5)$.",
  "assumed": "The two assumptions on the Green function, and for the sum rule the dispersion relation. Not in Lean: everything that the paper calls calculated or estimated, the lifetime included.",
  "main": ("lean/proton-decay/LeanProton/Coupling.lean", "constC_ge", "The lower bound for <i>C</i> in Lean"),
  "modules": r"LeanProton\.",
 },
 "d0-black-hole": {
  "short": "The energy of the black hole of D0-branes",
  "lede": "The next coefficient of the energy at low temperature, calculated from gravity and compared with computer simulations.",
  "fig": hole(), "cap": "Here $y=(E/N^2-a_0T^{14/5})/T^{23/5}$. Points: published simulations with their errors. Curve: $a_1$ and $a_2$ from gravity, $a_3$ fitted.",
  "ask": "The quantum mechanics of $N$ D0-branes at low temperature is dual to a black hole. Its energy can be calculated twice: from gravity with the corrections of string theory, and by simulating the matrices. Do the two agree beyond the first correction?",
  "head": "The result",
  "thm": "For large $N$, in units in which the ’t Hooft coupling is $1$, $$\\frac E{N^2}=a_0T^{14/5}+a_1T^{23/5}+a_2T^{29/5}+\\dots$$ $$a_2=13.725.$$",
  "after": "$a_0=7.407$ is classical, and $a_1=-12.375$ is due to Herderschee, Ivo, Lin and Wang (2026). With $a_3$ as the only free parameter, nine simulation points up to $T=0.9$ give $\\chi^2=10.6$ for $8$ degrees of freedom; with three further points it is $22.1$ for $11$.",
  "proved": "Which powers of $T$ occur (Proposition on orders). The constants that turn the radial integrals into $a_1$ and $a_2$, with rigorous bounds. The exponents in the tests by T-duality.",
  "assumed": "Not in Lean: the operator that gives the coupling, the radial integral, the numerical tests and the fits. They are programs, with their outputs.",
  "main": ("lean/d0-black-hole/LeanD0Hole/Constants.lean", "kappa12_I12", "The value of <i>a</i><sub>2</sub> from the integral, in Lean"),
  "modules": None,
 },
}
