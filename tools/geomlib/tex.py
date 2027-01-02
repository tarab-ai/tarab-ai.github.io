"""The formulas of THEOREMS.md, which are written in Unicode, as TeX. What is a name in Lean stays code."""
import html, re

B = chr(92)
SYM = {"ℝ": "mathbb R", "ℂ": "mathbb C", "ℤ": "mathbb Z", "ℚ": "mathbb Q", "ℍ": "mathbb H", "𝕜": "Bbbk", "𝔤": "mathfrak g", "𝓕": "mathcal F", "ℓ": "ell",
       "≤": "le", "≥": "ge", "≠": "ne", "∈": "in", "∉": "notin", "⊆": "subseteq", "→": "to", "⟶": "to", "↦": "mapsto", "⇄": "rightleftarrows", "∞": "infty",
       "⟪": "langle", "⟫": "rangle", "⟨": "langle", "⟩": "rangle", "‖": "|", "∫": "int", "∑": "sum", "⋂": "bigcap", "×": "times", "⊗": "otimes", "⊕": "oplus",
       "∘": "circ", "∧": "wedge", "·": "cdot", "•": "cdot", "∖": "setminus", "±": "pm", "∂": "partial", "∇": "nabla", "…": "dots", "⌋": "mathbin{" + B + "lrcorner}",
       "α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "varepsilon", "ζ": "zeta", "η": "eta", "θ": "theta", "ι": "iota", "κ": "kappa", "λ": "lambda",
       "μ": "mu", "ν": "nu", "ξ": "xi", "π": "pi", "ρ": "rho", "σ": "sigma", "φ": "varphi", "χ": "chi", "ψ": "psi", "ω": "omega",
       "Γ": "Gamma", "Δ": "Delta", "Λ": "Lambda", "Π": "Pi", "Σ": "Sigma", "Φ": "Phi", "Ω": "Omega", "½": "tfrac12"}
PLAIN = {"∣": "|", "⟦": "[", "⟧": "]", "ẋ": B + "dot x"}
SUP = dict(zip("⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁿᵏᵐᵇᵈʲᵗᶻ", "0123456789+-nkmbdjtz")) | {"ᵀ": "T", "ᴿ": "R", "†": B + "dagger "}
SUB = dict(zip("₀₁₂₃₄₅₆₇₈₉ₐᵢⱼₖₛₜₓᵣₙ", "0123456789aijkstxrn"))
OPS = "Hom Ext End Ric Hess Var Tr tr dim ker coker deg det div exp log sin cos tan cot coth cosh sinh tanh lim max min covol vol can var lip arc sec energy angle dist covolume fold proj fixing Ad br volume".split()
ROMAN = "II so sl SO SU RCD id const mean of".split()
JUXT = set("du dv dx dy dz ds dt dh dg df dK dF dI dq de dd Pu Pv Lu Kd na bd ac ab ax aR iv ih hU uv fg dw dα bi Wu xt kl gk db dE rn sec sf rg xy dM dN nk ni cu Af dr".split())
CODE = re.compile(r"[a-z]{2}[A-Z]|[a-z\]]\.[a-z]{3}|[a-z]\.[A-Z]|[a-z]{2}\.[a-z]|\.lean|[A-Za-z]{5,}(?!.*[=≤≥<])|∂μ|^Lp$|^abs ")
unknown = {}


def group(s, i):
    """The end of the bracket that opens at i."""
    k, close = 0, {"(": ")", "{": "}"}[s[i]]
    for j in range(i, len(s)):
        k += (s[j] == s[i]) - (s[j] == close)
        if k == 0:
            return j
    raise ValueError(s)


def tex(s):
    out, i, stack, n = "", 0, [], len(s)
    while i < n:
        c = s[i]
        nxt = s[i + 1] if i + 1 < n else ""
        if c == " " and i and re.match(r"[\w'₀-₉⁰-⁹ᵢⱼₐ]", s[i - 1]) and re.match(r"\w", nxt) and not s[i - 1].isdigit() and out[-2:] != B + ",":
            out += B + ","                                                  # f x, M i
            i += 1
        elif c == "Σ" and nxt == "_":
            out += B + "sum"
            i += 1
        elif nxt in ("̄", "̃"):                                     # bar, tilde
            out += B + ("bar{" if nxt == "̄" else "tilde{") + tex(c) + "}"
            i += 2
        elif c == "√":
            if nxt == "(":
                j = group(s, i + 1)
                out += B + "sqrt{" + tex(s[i + 2:j]) + "}"
                i = j + 1
            else:
                m = re.compile(r"\d+|det g|[^\W\d_](?:[₀-₉]|_[a-z])?").match(s, i + 1)
                out += B + "sqrt{" + tex(m[0]) + "}"
                i = m.end()
        elif c in SUP or c in SUB:
            T, mark = (SUP, "^") if c in SUP else (SUB, "_")
            j = i
            while j < n and s[j] in T:
                j += 1
            x = "".join(T[a] for a in s[i:j])
            out += ("{}" if i == 0 or s[i - 1] in " (" else "") + f"{mark}{{{x}}}"
            i = j
        elif m := re.compile(r"_(loc|[a-z]{2})(?![a-z])").match(s, i):
            out += "_{" + (B + "mathrm{loc}" if m[1] == "loc" else m[1]) + "}"
            i = m.end()
        elif c in "^_" and nxt == "(":
            j = group(s, i + 1)
            out += c + "{" + tex(s[i + 2:j]) + "}"
            i = j + 1
        elif c == "^" and nxt == " ":                                       # x ^ n, x ^ (n + 1)
            m = re.compile(r"\^ (\(|[^ )]+)").match(s, i)
            if m[1] == "(":
                j = group(s, i + 2)
                out, i = re.sub(r"(\\,)?\s*$", "", out) + "^{" + tex(s[i + 3:j]) + "}", j + 1
            else:
                out, i = re.sub(r"(\\,)?\s*$", "", out) + "^{" + tex(m[1]) + "}", m.end()
        elif c == "{":
            g = bool(out) and out[-1] in "^_"
            stack.append(g)
            out += "{" if g else B + "{"
            i += 1
        elif c == "}":
            out += "}" if stack.pop() else B + "}"
            i += 1
        elif c in SYM:
            out += B + SYM[c] + ("" if SYM[c][-1] in "|}" else " ")
            i += 1
        elif c in PLAIN:
            out += PLAIN[c]
            i += 1
        elif c == B:
            out += B + "setminus "
            i += 1
        elif m := re.compile(r"[A-Za-z]{2,}(?![\u0304\u0303])").match(s, i):
            x = m[0]
            if x in OPS:
                out += B + "operatorname{" + x + "}" + (B + "," if s[m.end():m.end() + 1] == " " and s[m.end() + 1:m.end() + 2] not in ("=", "≤", "≥", "") else "")
            elif x in ROMAN:
                out += B + ("text{ " if x in ("mean", "of") else "mathrm{") + x + ("" if x not in ("mean", "of") else " ") + "}"
            else:
                if x not in JUXT:
                    unknown.setdefault(x, s)
                out += x
            i = m.end()
        else:
            assert c.isascii(), (c, s)
            out += c
            i += 1
    assert not stack, s
    return out


def math(s):
    s = s.replace(B + "|", "|").replace("max x 0", "max(x, 0)")
    if CODE.search(re.sub(r"\b(?:const|coker|covolume|energy|angle|fixing)\b|_loc\b", "", s)):
        return f"<code>{html.escape(s, quote=False)}</code>"
    return f"${html.escape(tex(s), quote=False)}$"
