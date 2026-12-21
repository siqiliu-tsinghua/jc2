"""Produce the seven-variable reference for the positive degree-13 shape.

Run python3 -B tools/certificates/generate390_seven.py at the repository root.
All truncated products and linear combinations are checked again in Lean.
"""

from functools import cache
from itertools import product
from math import comb

from generate390_flat import ROOT, Expansion, ZERO, axis, inverse, pack, times
from generate390_rise import basis


WEIGHTS = (3, 3, 4, 5, 6, 6, 6)
ORIGIN = (0,)*7
UNITS = [axis(i, 7) for i in range(7)]
SS, TT, AA, BB, CC, JJ, KK = UNITS
FREE = [6]+list(range(8, 49))
PIVOTS = list(range(35))+list(range(47, 54))+[57, 59]
PAIR = [(1, 0), (0, 1), (1, 3), (6, 3), (4, 1),
        (0, 0), (0, 0), (5, 0), (0, 5), (5, 1)]


def mons(ws, d):
    if not ws:
        if d == 0:
            yield ()
        return
    for i in range(d//ws[0]+1):
        for tail in mons(ws[1:], d-i*ws[0]):
            yield (i,)+tail


def weight(m):
    return sum(x*y for x, y in zip(WEIGHTS, m))


def diff(a, b):
    return tuple(i-j for i, j in zip(a, b))


def power(k, u):
    return tuple(k*i for i in u)


S7, T7, A3, B2, C3 = (power(7, SS), power(7, TT), power(3, AA),
                      power(2, BB), power(3, CC))
TERMS = [m for d in range(22) for m in mons(WEIGHTS, d)]
assert len(TERMS) == 483


@cache
def splits(m):
    return [(a, diff(m, a)) for a in product(*(range(i+1) for i in m))]


def plain(h):
    """First differences of the rows, with their values before reducing."""
    p = times(h, h)
    f = times(p, p)
    g = times(f, h)
    r = times(f, p)
    t = times(r, h)
    d = times(r, [i*x for i, x in enumerate(h)])
    y = [sum((h[j]*(d[39+i-j] - j*t[39+i-j]) for j in range(i+1)), ZERO)
         for i in range(10)]
    z = [sum(((34+i-7*j)*h[j]*r[34+i-j] for j in range(i+1)), ZERO)
         for i in range(9)]
    return f[23:]+g[28:]+y+z


def linear():
    h = [Expansion({1: comb(40, i) % 7}, axis(i)) for i in range(49)]
    mat = []
    for i, e in enumerate(plain(h)):
        assert e.ref[1] % 7 == 0
        u, v = PAIR[i-47] if 47 <= i < 57 else (0, 0)
        mat.append([e.ref[1]//7 % 7, 0, 0, -u % 7, -v % 7]+[e.error[j] for j in FREE])
    return mat


# Encode a degree-48 polynomial as a single integer. Each product sums at
# most 128*49 terms of size <=36 before the 24-bit digits are read.
def encode(v):
    return sum(x << (24*i) for i, x in enumerate(v))


def digits(p):
    return [((p >> (24*i)) & 0xffffff) % 7 for i in range(49)]


def conv(p, q, m):
    assert len(splits(m)) <= 128
    return encode(digits(sum(p.get(a, 0)*q.get(b, 0) for a, b in splits(m))))


def evaluate(h, work, m):
    p, f, g, r, t, far, d = work
    d[m] = encode([i*x % 7 for i, x in enumerate(digits(h[m]))])
    p[m] = conv(h, h, m)
    f[m] = conv(p, p, m)
    g[m] = conv(f, h, m)
    r[m] = conv(f, p, m)
    t[m] = conv(r, h, m)
    far[m] = conv(r, d, m)
    y = [0]*10
    z = [0]*9
    for a, b in splits(m):
        hh, u, s, v = (digits(w[k]) for w, k in ((h, a), (far, b), (t, b), (r, b)))
        for i in range(10):
            y[i] += sum(hh[j]*(u[39+i-j]-j*s[39+i-j]) for j in range(i+1))
        for i in range(9):
            z[i] += sum((34+i-7*j)*hh[j]*v[34+i-j] for j in range(i+1))
    return digits(f[m])[23:]+digits(g[m])[28:]+[q % 7 for q in y+z]


def reference(mat):
    _, _, inv = inverse([mat[i][3:] for i in PIVOTS])
    # Prescribe the coefficients 2,3,4,5,7 using the five free directions.
    dirs = [(0, 40), (2, 38), (2, 39), (2, 40), (3, 40), (7, 40)]
    h = {m: encode([comb(t, j-k) % 7 if j >= k else 0 for j in range(49)])
         for m, (k, t) in zip([ORIGIN]+UNITS, dirs)}
    work = [{} for _ in range(7)]
    raw = {}
    for m in TERMS:
        h.setdefault(m, 0)
        val = evaluate(h, work, m)
        if sum(m) <= 1 and m not in (JJ, KK):
            assert not any(val)
        else:
            w = [val[i]-int(m == JJ and i == 57)-int(m == KK and i == 59) for i in PIVOTS]
            sol = [-sum(x*y for x, y in zip(row, w)) % 7 for row in inv]
            h[m] = sum(t << (24*j) for j, t in zip(FREE, sol[2:]))
            val = evaluate(h, work, m)
            assert all((val[i]-int(m == JJ and i == 57)-int(m == KK and i == 59)+mat[i][3]*sol[0]+mat[i][4]*sol[1]) % 7 == 0
                       for i in PIVOTS)
        raw[m] = val
    coeffs = list(zip(*(digits(h[m]) for m in TERMS)))
    return coeffs, raw

EXTRA = [54, 55, 56]


def units(i):
    out = [0]*66
    out[i] = 1
    if 47 <= i < 57:
        u, v = PAIR[i-47]
        out[47] -= u
        out[48] -= v
    return out


def solutions(raw, names, select):
    terms = [m for m in TERMS if select(m)]
    forms = {k: [(row[i]-sum(w*x for w, x in zip(PAIR[i-47], row[47:49]))) % 7
                 if i < 57 else row[i] for i in EXTRA] for k, row in raw.items()}
    # Shifts of the eight unused rows through weight twenty-one.
    combos = [(m, j) for m in TERMS if weight(m) <= 10 for j in range(len(EXTRA))]
    data = [[forms.get(diff(k, m), [0]*8)[j] for k in terms] for m, j in combos]
    rows = basis(data, range(len(terms)))
    for name in names:
        v = [int(k == name) if isinstance(name, tuple) else -raw[k][name] % 7
             for k in terms]+[0]*len(data)
        for r in rows:
            lead = next(i for i, x in enumerate(r) if x)
            if v[lead]:
                v = [(x-v[lead]*y) % 7 for x, y in zip(v, r)]
        assert not any(v[:len(terms)]), name
        shift = {}
        for x, (m, j) in zip(v[len(terms):], combos):
            if not x:
                continue
            for i, c in enumerate(units(EXTRA[j])):
                if c:
                    shift[(m, i)] = (shift.get((m, i), 0)-x*c) % 7
        if isinstance(name, int):
            shift[(ORIGIN, name)] = (1+shift.get((ORIGIN, name), 0)) % 7
        yield [(m, i, x) for (m, i), x in sorted(shift.items()) if x]



def steps(raw):
    def get(i):
        return [(ORIGIN, i, 1)]
    return ([get(i) for i in list(range(36))+[40]]
            +list(solutions(raw, list(range(47, 54)), lambda m: m != T7))
            +[get(57), get(59)])


def read(mat, raw, seq):
    out = [0]*47
    for m, i, x in seq:
        if m == ORIGIN:
            out = [(a+x*b) % 7 for a, b in zip(out, mat[i])]
        if diff(T7, m) in raw:
            out[2] = (out[2]+x*raw[diff(T7, m)][i]) % 7
    out[1] = int(seq == [(ORIGIN, 35, 1)])
    return out
def lean_header(source, title):
    return f"""module

public import J2.ThreeNinetyOne.Eleven.{source}

/-! # {title}

Generated by tools/certificates/generate390_seven.py.
-/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Thirteen.Seven

"""


END = "\nend J2.ThreeNinetyOne.Eleven.Thirteen.Seven\n"


def literal(t):
    return str(t).replace(" ", "")


def items(name, values):
    body = ",\n    ".join(map(str, values))
    return f"""def {name} (i : ℕ) : ℕ :=
  let data := [
    {body}]
  data[i]?.getD 0

"""


ORDER = sorted(TERMS, key=lambda m: sum(a*b for a, b in zip(m, (1023,1024,1422,1786,2060,2102,2120))))


def terms(c):
    if sum(bool(v) for v in c) <= 6:
        return literal([(m, v) for m, v in zip(TERMS, c) if v])
    order = ORDER
    values = dict(zip(TERMS, c))
    num = sum(values[m] << (3*i) for i, m in enumerate(order))
    return "unpack ordered "+str(num)


def plan(s):
    return ",\n    ".join("("+str(i)+","+literal([(m, x) for m, k, x in s if k == i])+")"
                           for i in sorted(set(i for _, i, _ in s)))


def emit():
    from generate390_flat import blocks
    mat = linear()
    coeffs, raw = reference(mat)
    seq = steps(raw)
    matrix = [read(mat, raw, l) for l in seq]
    matrix = [r[:2]+r[3:] for r in matrix]
    _, _, inv = inverse(matrix)
    assert all(not x for x in inv[0][37:])
    data = lean_header("ThirteenSevenTable", "A reference root and the combinations of the response rows")
    data += "set_option maxRecDepth 16000\n\ndef ordered : List Mon :=\n  ["
    data += ",\n   ".join(literal(m) for m in ORDER)+"]\n\n"
    data += "def reference : ℕ → Terms\n"
    data += "".join(f"  | {i} => {terms(c)}\n" for i, c in enumerate(coeffs))
    data += "  | _ => []\n\ndef steps : ℕ → Plan\n"
    data += "".join(f"  | {i} => [{plan(s)}]\n" for i, s in enumerate(seq))
    data += "  | _ => []\n\n"
    data += items("matrix", map(pack, matrix))
    data += items("inverse", map(pack, inv))
    (ROOT/"ThirteenSevenTableData.lean").write_text(data.rstrip()+"\n"+END)

    cert = lean_header("ThirteenSevenTableData", "The fourth and fifth powers in the weighted comparison")
    cert += """open Check.LinearMod

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000

theorem heads : ∀ i : Fin 49, head (reference i) = entry i := by
  decide +kernel

def aligned (i : ℕ) : Prop :=
  (∀ j ∈ steps i, j.1 < limit i) ∧ Valid 21 46 (table reference (steps i)) (matrix i)

instance (i : ℕ) : Decidable (aligned i) := by unfold aligned; infer_instance

"""
    (ROOT/"ThirteenSevenTableSpec.lean").write_text(cert.rstrip()+"\n"+END)
    options = """open Check.LinearMod

set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

"""
    parts = blocks([4, 8, 14, 20, 26, 28, 31, 34, 37, 38, 39, 40, 41, 42, 44, 46])
    name = "ThirteenSevenTableSpec"
    for suffix, title, stop in [
            ("Front", "Fourth powers through degree forty-eight", 28),
            ("Middle", "Fifth powers in the comparison matrix", 38),
            ("First", "First two projected columns", 40),
            ("Next", "Next three projected columns", 44),
            ("End", "The two new coordinates", None)]:
        check = lean_header(name, title)+options
        if stop:
            marker = f"set_option maxHeartbeats 5000000 in\ntheorem upto_{stop}"
            prefix, parts = parts.split(marker)
            parts = marker+parts
        else:
            prefix = parts
        name = "ThirteenSevenTable"+suffix
        check += prefix.replace("maxHeartbeats 5000000", "maxHeartbeats 12000000")
        (ROOT/(name+".lean")).write_text(check.rstrip()+"\n"+END)
    cert = lean_header(name, "Inverse of the seven-coordinate comparison matrix")+options
    cert += """
theorem invertible : ∀ i j : Fin 46,
    (product 46 (packed inverse) (packed matrix) i j - identity i j) % 7 = 0 := by
  decide +kernel

theorem initial : ∀ j : Fin 46, 37 ≤ j.val → packed inverse 0 j = 0 := by
  decide +kernel
"""
    (ROOT/"ThirteenSevenTableProof.lean").write_text(cert+END)


if __name__ == "__main__":
    emit()
