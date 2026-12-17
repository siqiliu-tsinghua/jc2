"""Certificates for the elevenfold terminal angle on path 336-224-306.

Run with python-flint. Only the generated Lean files enter the build.
The auxiliary polynomial has six nonconstant coefficients, of weights 1..6.
All identities are checked by the Lean kernel in the homogeneous grading.
"""

from collections import deque
from functools import lru_cache
from pathlib import Path

from flint import nmod_mat as Matrix, nmod_mpoly_ctx

OUT = Path(__file__).resolve().parents[2] / "J2" / "Mother26" / "Angle"
P = 37


def inv(a):
    return pow(a, -1, P)


def convert(q):
    return {tuple(m): int(v) for m, v in q.terms()}


def equations():
    """Solve the two linear equations at indices 1..11, then read the tail."""
    ring = nmod_mpoly_ctx.get(tuple("abcdef"), P)
    l = [ring.constant(1), *ring.gens()]
    f, g, k, eq = [l[0]], [l[0]], [l[0]], []
    for n in range(1, 23):
        u = sum((27-3*(n-i)+i)*l[i]*f[n-i] for i in range(1, min(6, n)+1)
                if n-i <= 11) * inv(27)
        v = sum((27-2*(n-i)+i)*l[i]*g[n-i] for i in range(1, min(6, n)+1)
                if n-i <= 16) * inv(27)
        v -= sum(f[i]*f[n-i] for i in range(1, n) if max(i, n-i) <= 11)
        if n <= 16:
            v += u*((27-2*n)*inv(27) % P)
        if n <= 11:
            f.append(v*(27**2*inv(27**2+135*n-6*n*n) % P))
            k.append((f[n]-sum(k[i]*k[n-i] for i in range(1, n)))*inv(2))
            u += f[n]*((27-3*n)*inv(27) % P)
        else:
            eq.append(v+ring.constant(0))
        if n <= 16:
            g.append(u)
    return tuple(list(map(convert, row)) for row in (f[1:], g[1:], k[1:], eq))


def weight(m):
    return sum(i*a for i, a in enumerate(m, 1))


def degree(q):
    return weight(next(iter(q)))


@lru_cache(None)
def monomials(n, d=6):
    if n < 0:
        return []
    if d == 1:
        return [(n,)]
    return [t+(i,) for i in range(n//d+1) for t in monomials(n-i*d, d-1)]


def saturation(eqs, cap=28):
    """Put l₆=1 for the search. Retain every drop in weight and expand
    the intermediate row operations between two such cancellations.
    """
    # Each variable occupies one byte. The weight is in the top byte.
    def code(m):
        return ((weight(m)-m[5]*6) << 56) + sum(a << (8*i) for i, a in enumerate(m[:5]))

    def grow(c, n):
        d = n-(c >> 56)
        assert d >= 0 and d % 6 == 0
        return (*(c >> (8*i) & 255 for i in range(5)), d//6)

    levels = [deque() for _ in range(cap+1)]
    columns = []
    for n in range(cap+1):
        cuts = sorted(monomials(n, 5), key=lambda z: (z[0], *z[::-1]))
        columns.extend(code(m+(0,)) for m in cuts)

    @lru_cache(None)
    def keys(n):
        return [x for x in reversed(columns) if x >> 56 <= n and (n-(x >> 56)) % 6 == 0]

    weights = list(map(degree, eqs))
    for i, n in enumerate(weights):
        levels[n].append((-i-1, None))
    shifts = [((i+1) << 56)+(1 << (8*i)) for i in range(5)]
    pivots, rows, steps, drops = {}, [], [], []
    while any(levels):
        n = next(i for i, level in enumerate(levels) if level)
        src, shift = levels[n].popleft()
        if src < 0:
            q = {code(m): x for m, x in eqs[-src-1].items()}
        else:
            q = {x+shift: v for x, v in rows[src].items()}
        used, r = {}, {}
        for key in keys(n):
            a = q.get(key, 0) % P
            if not a:
                continue
            if key in pivots:
                j = pivots[key]
                used[j] = a
                for c, x in rows[j].items():
                    q[c] = q.get(c, 0)-a*x
            else:
                r[key] = a
        if not r:
            continue
        lead, i = next(iter(r)), len(rows)
        v = inv(r[lead])
        pivots[lead] = i
        rows.append({m: a*v % P for m, a in r.items()})
        steps.append((n, src, shift, used, v))
        d = lead >> 56
        if n > d:
            drops.append(i)
        for j, inc in enumerate(shifts, 1):
            if d+j <= cap:
                levels[d+j].append((i, inc))

    need = set(drops)
    for i in reversed(range(len(steps))):
        if i in need:
            _, src, _, used, _ = steps[i]
            if src >= 0:
                need.add(src)
            need.update(used)
    expand, output = {}, []
    for i in sorted(need):
        n, src, shift, used, v = steps[i]
        if src < 0:
            r = {(-src-1, 0): 1}
        else:
            r = {(j, m+shift): a for (j, m), a in expand[src].items()}
        for j, a in used.items():
            for m, x in expand[j].items():
                r[m] = r.get(m, 0)-a*x
        r = {k: a*v % P for k, a in r.items() if a % P}
        if i in drops:
            d = max(rows[i]) >> 56
            poly = {grow(k, d): a for k, a in rows[i].items()}
            proof = {(j, grow(m, n-weights[j])): a for (j, m), a in r.items()}
            output.append((n, d, poly, proof))
            r = {(len(weights), 0): 1}
            weights.append(d)
        expand[i] = r
    return output


def pivot(a):
    b, rank = a.rref()
    return [next(i for i, x in enumerate(row) if x) for row in b.tolist()[:rank]]


def select(a, rows, cols):
    return Matrix([[int(a[i, j]) for j in cols] for i in rows], P)


def reducer(polys, n, mod_first=False):
    """Return both the remainder and its expression in the given relations."""
    weights = list(map(degree, polys))
    keys = sorted(monomials(n), reverse=True)
    idx = {a: i for i, a in enumerate(keys)}
    cols = [(i, a) for i, d in enumerate(weights) for a in monomials(n-d)]
    m = Matrix(len(cols), len(keys), P)
    for j, (i, a) in enumerate(cols):
        for b, v in polys[i].items():
            m[j, idx[tuple(x+y for x, y in zip(a, b))]] = v
    rs = sorted(range(len(cols)), key=lambda i: weights[cols[i][0]])
    cs = list(reversed(range(len(monomials(n-1)) if mod_first else 0, len(keys))))
    rows = [rs[i] for i in pivot(select(m, rs, cs).transpose())]
    basis = select(m, rows, range(len(keys)))
    piv = [cs[j] for j in pivot(select(basis, range(len(rows)), cs))]
    dual = select(basis, range(len(rows)), piv).inv()

    def reduce(q):
        r = Matrix([[q.get(keys[j], 0) for j in piv]], P)*dual
        pr = {cols[rows[i]]: int(a) for i, a in enumerate(r.tolist()[0]) if a}
        f = (Matrix([[q.get(k, 0) for k in keys]], P)-r*basis).tolist()[0]
        return {k: int(v) for k, v in zip(keys, f) if v}, pr

    return reduce


def lift(q, n):
    assert all(m[0]+n >= 0 for m in q)
    return {(m[0]+n, *m[1:]): a for m, a in q.items()}


def first(polys):
    """Express l₆⁴ in the ideal obtained by adjoining l₁."""
    rem, pr = reducer(polys, 24, True)({(0, 0, 0, 0, 0, 4): 1})
    pr.update({(len(polys), m): v for m, v in lift(rem, -1).items()})
    return pr


def chain(polys, k):
    """Keep every power of t = l₂/l₁² at weight 20."""
    red = reducer(polys, 22)
    words, proofs = [{(20, 0, 0, 0, 0, 0): 1}], []
    for _ in range(42):
        rem, pr = red({(m[0], m[1]+1, *m[2:]): a for m, a in words[-1].items()})
        words.append(lift(rem, -2))
        proofs.append(pr)
    keys = monomials(20)
    a = Matrix([[row.get(m, 0) for m in keys] for row in words[:-1]], P)
    piv = pivot(a)
    assert len(piv) == 42
    dual = select(a, range(42), piv).inv()

    def coordinates(q):
        r = Matrix([[q.get(keys[j], 0) for j in piv]], P)*dual
        assert (r*a).tolist()[0] == [q.get(m, 0) for m in keys]
        return [int(x) for x in r.tolist()[0]]

    modulus = [(-x) % P for x in coordinates(words[-1])]+[1]
    args = []
    red = reducer(polys, 20)
    for i in range(6, 12):
        rem, pr = red(lift(k[i-1], 20-i))
        args.append((coordinates(rem), pr))
    return words, proofs, modulus, args


def terms(q):
    def number(m, a):
        assert 0 < a < P and max(m[1:]) < 16
        return str(a+64*sum(x << (4*i) for i, x in enumerate(m[1:])))

    return "["+",".join(number(m, a) for m, a in sorted(q.items()))+"]"


def combination(r, size):
    # The checker uses a stack, and tests that the entire sum vanishes.
    groups = {}
    for (i, m), a in sorted(r.items()):
        if a % P:
            groups.setdefault(size-i-1, {})[m] = -a % P
    return "["+",\n    ".join(f"({i},{terms(q)})" for i, q in sorted(groups.items()))+"]"


def write(name, parent, lines, extra=()):
    imports = "\n".join("public import J2.Mother26.Angle."+v for v in (parent, *extra))
    header = f"""module

{imports}

/-! Generated by tools/certificates/generate336_angle.py. -/

@[expose] public section
namespace J2.Mother26.Angle.Data

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

"""
    body = "\n\n".join(lines)
    (OUT / (name+".lean")).write_text(header+body+"\n\nend J2.Mother26.Angle.Data\n")


def generate():
    f, g, k, eq = equations()
    blocks = ["[\n  "+",\n  ".join(map(terms, v))+"]" for v in (f, g, k, eq)]
    write("Inputs", "Model", [
        "def model : Model := ⟨"+",\n  ".join(blocks)+"⟩",
        "theorem inputs_ok : model.check = true := by decide +kernel"])
    steps = saturation(eq)
    polys = eq+[q for _, _, q, _ in steps]
    size = len(polys)
    rows = []
    for i, (n, d, q, pr) in enumerate(steps):
        rows.append(f"def s{i} : Step := ⟨{d},{(n-d)//6},\n  {terms(q)},\n  "
                    +combination(pr, len(eq)+i)+"⟩")
    names = ",".join("s"+str(i) for i in range(len(steps)))
    rows += ["def steps : List Step := ["+names+"]",
             "def basis : Table := extend model.inputs steps",
             "def first : Combination := "+combination(first(polys), size+1),
             "theorem steps_ok : run model.inputs steps = true := by decide +kernel",
             """theorem first_ok :
    valid 6200 (plus (atom 4 1) (combine ((1,atom 0 1)::basis) 24 first)) = true := by
  decide +kernel"""]
    write("Saturation", "Inputs", rows)

    words, proofs, modulus, args = chain(polys, k)
    data = [f"({terms(v)},\n    {combination(r, size)})" for v, r in zip(words[1:], proofs)]
    rows = ["def powers : Chain := [\n  "+",\n  ".join(data)+"]",
            "def modulus : List ℕ := "+str(modulus),
            "theorem powers_ok : follow basis (atom 0 1) powers = true := by decide +kernel",
            """theorem modulus_ok : valid 6200 (substitute powers modulus) = true := by
  decide +kernel"""]
    for i, (a, r) in enumerate(args, 6):
        rows += [f"def v{i} : List ℕ := {a}", f"def r{i} : Combination := "+combination(r, size),
                 f"theorem v{i}_ok : represents basis powers (model.S {i}) v{i} r{i} = true := by\n"
                 "  decide +kernel"]
    write("Coordinates", "Saturation", rows)
    return modulus, [a for a, _ in args]


CLOCK = [0, -64827, 194481, -307503, 371736, -383616, 343809, -238176, 109440, -30720, 4096]


def bezout(modulus, values):
    """Invert the angular obstruction in the algebra modulo the two moduli.

    The two divisions then recover an identity in the ordinary polynomial
    ring. The inverse and both quotients are sufficient for verification.
    """
    ring = nmod_mpoly_ctx.get(("x", "t"), P)
    x, t = ring.gens()

    def curve(v, z):
        return sum(a*z**i for i, a in enumerate(v))

    h, m = curve(CLOCK, x), curve(modulus, t)
    a, b, c, d, e, f = [curve(v, t) for v in values]
    c, d, e, f = 4*c, 16*d, 64*e, 256*f
    r, s = -7*(1+x), 14-4*x
    n, u, v = 21*a*b, 4*r*b*b, (r+s)*a*c
    xx = a*b*(r+2*s)*d+(u-2*v)*c-n*d
    yy = a*b*(r+3*s)*e+(2*u-3*v)*d-n*e
    zz = a*b*(r+4*s)*f+(3*u-4*v)*e-2*n*f
    b, c, d, e = n*b, n*c, n*d, n*e
    k, u, v = c*c+b*xx, c*xx-b*yy, c*yy+xx*xx
    z = k*k*zz+2*u*k*(yy-e)+(u*u+2*v*k)*(xx-d)-4*u*v*c-2*v*v*b

    def coords(w):
        return [int(w[i, j]) for i in range(10) for j in range(42)]

    w = z % h % m
    mat = Matrix([coords(w*x**i*t**j % h % m) for i in range(10) for j in range(42)], P)
    c = mat.inv().tolist()[0]
    q = sum(int(a)*x**(i//42)*t**(i%42) for i, a in enumerate(c))
    r = 1-z*q
    b, d = r//h, (r % h)//m
    assert z*q+h*b+m*d == 1

    def table(w):
        i, j = map(int, w.degrees())
        return [[int(w[a, b]) for b in range(j+1)] for a in range(i+1)]

    return [table(w) for w in (q, b, d)]


def write_bezout(modulus, values):
    qs = bezout(modulus, values)
    rows = []
    for name, q in zip(("angular", "mother", "remainder"), qs):
        table = "[\n  "+",\n  ".join("["+",".join(map(str, row))+"]" for row in q)+"]"
        rows.append(f"def {name} : List (List ℕ) := "+table)
    rows.append("""theorem bezout_ok :
    Bi.check (obstruction Bi.indet (Bi.line v6) (Bi.line v7) (Bi.line v8)
      (Bi.line v9) (Bi.line v10) (Bi.line v11) * Bi.read angular +
      Bi.curve clock * Bi.read mother + Bi.line modulus * Bi.read remainder -
      (↑(1:ℕ) : Bi.Grid)) = true := by
  decide +kernel""")
    write("Bezout", "Coordinates", rows, extra=("Bivariate",))


if __name__ == "__main__":
    write_bezout(*generate())
