#!/usr/bin/env python3
"""Generate the characteristic-29 seven-site certificates using python-flint.

Run from the repository root. Only the data section of SevenBase is generated.
Each witness is verified separately by the Lean kernel.
"""

from math import prod
import flint as fl
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import argparse
from functools import lru_cache
p = 29
R = fl.fmpz_mod_poly_ctx(p)
x = R([0, 1])


def weights(t, d):
    return sum((a * b for a, b in zip(t, d)))

@lru_cache(None)
def mons(d, N):
    if not d:
        return [()] if N >= 0 else []
    return [t + (e,) for e in range(N // d[-1] + 1) for t in mons(d[:-1], N - e * d[-1])]


def setup(n, k, a):
    """Coefficients of F and the four trailing equations from 3*F'*G=2*F*G' in reversed coordinates."""
    T = fl.fmpz_mod_mpoly_ctx.get(tuple('bcde'[:k - 1]), p)
    D = [T.constant(1), T.constant(a), *T.gens()]
    A = [T.constant(1)]
    for i in range(1, n + k):
        A.append(sum(((5 * j - 3 * i) * D[j] * A[i - j] for j in range(max(1, i - n), min(k, i) + 1)), T.constant(0)) * pow(3 * i, -1, p))
    return (T, D, A[:n + 1], A[n + 1:])
d = (2, 3, 4, 5)


def weight(a):
    return weights(a, d)


def deg(f):
    return max(map(weight, f.monoms()))


def order(t):
    return (t[-1], -weight(t), t[::-1])


def rref(data, N, key=order, proof=False):
    m = sorted(mons(d, N), key=key)
    index = {a: i for i, a in enumerate(m)}
    lines = [(i, a) for i, f in enumerate(data) for a in mons(d, N - deg(f))]
    if not lines:
        return []
    rows = []
    for l, (i, a) in enumerate(lines):
        r = [0] * (len(m) + (len(lines) if proof else 0))
        for b, c in data[i].terms():
            r[index[tuple((i + j for i, j in zip(a, b)))]] = int(c)
        if proof:
            r[len(m) + l] = 1
        rows.append(r)
    M, r = fl.nmod_mat(rows, p).rref()
    out = []
    for v in M.tolist()[:r]:
        t = {b: int(c) for b, c in zip(m, v) if c}
        if t:
            out.append((next(iter(t)), T.from_dict(t), [(line, int(z)) for line, z in zip(lines, v[len(m):]) if z]))
    return out


def saturation():
    """Weight b,c,d,e by 2,3,4,5. Eliminate monomials free of e first. Divide the resulting equations by e, known nonzero."""
    data = F[:]
    steps = []
    while True:
        for N in range(10, 21):
            L = rref(data, N)
            P = {v for v, f, h in rref(data, N - 5)}
            fresh = []
            for v, f, h in L:
                if v[-1] > 0 and v[:-1] + (v[-1] - 1,) not in P:
                    fresh.append(v)
            if fresh:
                break
        if not fresh:
            return (data, steps)
        L = rref(data, N, proof=True)
        for v, f, h in L:
            if v in fresh:
                g = f // D[-1] ** v[-1]
                data.append(g)
                steps.append((N, v, g, h))
T, D, A, F = setup(7, 5, 1)
b, c, dd, e = T.gens()


def keyval(t):
    return prod((a ** i for a, i in zip((2, 3, 5, 7, 11), t)))


def term(t):
    return '*'.join((f'{a}^{i}' for a, i in zip((2, 3, 5, 7, 11), t) if i)) or '1'


def lean(xs):
    return '[' + ','.join(xs) + ']'


def pol(g, pretty=False):
    return lean((f'({(term(t) if pretty else keyval(t))},{v})' for t, v in sorted(g.terms(), key=lambda a: keyval(a[0]))))


def combo(h, l):
    return lean((f'({l - 1 - i},{keyval(a)},{v})' for (i, a), v in h))


def first(a):
    q = '0' if not a else 'y'
    _, _, _, F = setup(7, 5, a)
    label = 'base' if a == 1 else 'flat'
    for i, f in enumerate(F, 8):
        print(f'def {label}{i} : Check.Sum := {pol(f, True)}')
    print(f'def {label} : List Check.Sum := [{label}11,{label}10,{label}9,{label}8]\n')
    print(f"omit [CharP K 29] in\nset_option maxHeartbeats 1400000 in\ntheorem {label}_data {('' if not a else '(y : K) ')}(h : KnownSeven f1 f2 f3 f4 f5 f6 f7 {a} b c d e) :")
    print(f'    Zeroes (point b c d e {q}) {label} := by')
    print(f'  have h0 : Zeroes (point b c d e {q}) [] := by simp [Zeroes]')
    for i in range(8, 12):
        print(f'  have h{i} : Check.eval (point b c d e {q}) {label}{i} = 0 := by')
        print(f"    simp only [{label}{i},Check.eval,{('value_one,' if a == 1 and i == 8 else '')}value_mul,value_pow,")
        print('      ' + ',\n      '.join(('value_prime _ (by decide : Nat.Prime ' + str(x) + ')' for x in [2, 3, 5, 7])) + ']')
        print(f'    norm_num [point]\n    linear_combination h.val{i}')
    print('  exact ((((h0.cons h8).cons h9).cons h10).cons h11)\n')
fs, steps = saturation()


def row(i, g, h, base='base', ef=False):
    prev = f'list{i - 1}' if i > 1 else base
    st = 'stepE he' if ef else 'step'
    print(f'def line{i} : Check.Sum := {pol(g)}')
    print(f'def cert{i} : Combo := {combo(h, i + 3)}')
    print(f'def list{i} := line{i} :: {prev}\n')
    print(f'set_option maxHeartbeats 8000000 in\ntheorem ok{i} : modProof 29 {prev} (0,0,' + ('times (7,1) ' if ef else '') + f'line{i}) cert{i} = true := by\n  decide +kernel\n')


def chain(lo, hi):
    for j in range(lo, hi + 1):
        _, v, g, h = steps[j - 1]
        assert v[-1] == 1
        row(j, g, h, ef=True)
    prev = 'base' if lo == 1 else 'list' + str(lo - 1)
    print(f'theorem sat{hi} (he : value σ 7 ≠ 0) (h : Zeroes σ {prev}) : Zeroes σ list{hi} := by')
    for j in range(lo, hi + 1):
        print(f'  have h := stepE he h ok{j}')
    print('  exact h')


def const(m):
    return T.constant(m)
r = rref(fs, 14, key=lambda m: (-weight(m), m), proof=True)
basis = sorted(set(mons(d, 14)) - {v for v, g, h in r})
assert len(basis) == 24


def reduce(f):
    """Return the remainder in the 24-dimensional basis and a witness in the saturated rows."""
    out = {}
    for v, g, h in r:
        if not (z := int(f[v])):
            continue
        f -= z * g
        for l, c in h:
            out[l] = (out.get(l, 0) + z * c) % p
    return (f, [(l, c) for l, c in out.items() if c])


def value(f):
    return [int(f[a]) for a in basis]
U = [const(1)]
reps = []
for n in range(1, 25):
    u, proof = reduce(U[-1] * b)
    if proof:
        if reps:
            proof.append(((len(fs) + len(reps) - 1, (1, 0, 0, 0)), 1))
        reps.append((b ** n - u, proof))
    U.append(u)
assert len(reps) == 18
inv = fl.nmod_mat([value(u) for u in U[:24]], 29).inv()


def expand(f):
    """Express a basis element in powers of b, with a witness."""
    w = (fl.nmod_mat([value(f)], 29) * inv).tolist()[0]
    H = [((i + len(fs), (0,) * 4), int(c)) for i, c in enumerate(w[7:]) if c]
    s = sum((int(c) * b ** i for i, c in enumerate(w)))
    assert f + sum((v * reps[j - len(fs)][0] for (j, _), v in H)) == s
    return (s, H)


def finish():
    for tag, (g, h) in enumerate(reps[:-1], len(steps) + 1):
        row(tag, g, h)
    last, cert = expand(U[-1])
    row(len(steps) + 18, b ** 24 - last, reps[-1][1] + [(l, -c % 29) for l, c in cert])
    lo = len(steps) + 1
    hi = lo + 17
    print(f'theorem span (h : Zeroes σ list{lo - 1}) : Zeroes σ list{hi} := by')
    for j in range(lo, hi + 1):
        print(f'  have h := step h ok{j}')
    print('  exact h')


def aspoly(g):
    return R([int(g[i, 0, 0, 0]) for i in range(1 + deg(g) // 2)])
minpol = x ** 24 - aspoly(expand(U[-1])[0])
fac = sorted((q for q, i in minpol.factor()[1]), key=lambda q: q.degree())
assert [q.degree() for q in fac] == [1, 6, 7, 10]


def times(a, b, q=None):
    v = [R([]) for _ in range(len(a) + len(b) - 1)]
    for i, r in enumerate(a):
        for j, s in enumerate(b):
            v[i + j] += r * s
    if q is None:
        return v
    return [r % q for r in v]


def conj(q):
    """For the site polynomial H and parameter factor q, find L, Z such that H*L + q*Z is the norm in the site coordinate."""
    m = q.degree()
    initial = [aspoly(expand(g)[0]) for g in reversed(A)]
    H = [f % q for f in initial]
    L = [R([1])]
    P = H
    for _ in range(1, m):
        P = [r.pow_mod(29, q) for r in P]
        L = times(L, P, q)
    W = times(H, L)
    V = R([int((r % q)[0]) for r in W])
    assert all(((r % q).degree() <= 0 for r in W))
    Z = [(V[i] - r) // q for i, r in enumerate(W)]
    while Z and Z[-1] == 0:
        Z.pop()
    return (H, L, Z, V)


def packing(f):
    return sum((int(c) * 64 ** i for i, c in enumerate(f.coeffs())))


def by_y(v):
    return lean((f'({2 ** j},{u})' for j in range(1 + max((g.degree() for g in v), default=-1)) if (u := sum((int(g[j]) * 64 ** i for i, g in enumerate(v))))))


def factor():
    for q in fac:
        print(f'def fac{q.degree()} : Codes := {by_y([q])}')
    print("""
def splitProduct := Check.mul (unpack 11 fac1) (Check.mul (unpack 11 fac6)
  (Check.mul (unpack 11 fac7) (unpack 11 fac10)))

theorem splitCheck : modProof 29 list37 (0,0,splitProduct) [(0,1,1)] = true := by decide +kernel

theorem split (h : Zeroes σ list37) :
    eval σ (unpack 11 fac1) = 0 ∨ eval σ (unpack 11 fac6) = 0 ∨
    eval σ (unpack 11 fac7) = 0 ∨ eval σ (unpack 11 fac10) = 0 := by
  have hh : eval σ splitProduct = 0 := h.modProof splitCheck
  simpa only [splitProduct,eval_mul,mul_eq_zero] using hh
""")
    expr = lean((f'({term(t + (i,))},{v})' for _, t, i, v in sorted(((keyval(t + (i,)), t, i, v) for i, g in enumerate(reversed(A)) for t, v in g.terms()))))
    print('def rootEq : Check.Sum := ' + expr)
    print("""
omit [CharP K 29] in
set_option maxHeartbeats 1400000 in
theorem root_eq {y b c d e f1 f2 f3 f4 f5 f6 f7 : K}
    (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 1 b c d e)
    (hy : y^7+f1*y^6+f2*y^5+f3*y^4+f4*y^3+f5*y^2+f6*y+f7 = 0) :
    eval (point b c d e y) rootEq = 0 := by
  rw [h.val1,h.val2,h.val3,h.val4,h.val5,h.val6,h.val7] at hy
  simp only [rootEq,eval,value_one,value_mul,value_pow,
    value_prime _ (by decide : Nat.Prime 2),value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 5),value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 11)]
  norm_num [point]
  linear_combination hy

def source (q : Codes) := unpack 11 q :: rootEq :: list37
""")


def proj(q):
    m = q.degree()
    H, L, Z, V = conj(q)
    out = ['(1,1,1)']
    for i, f in enumerate(reversed(A)):
        g, rows = expand(f)
        for (j, _), c in rows:
            out.append(f'({2 + 40 - j},{11 ** i},{c})')
        a, rem = divmod(aspoly(g), q)
        assert rem == H[i]
        for j, c in enumerate((-a).coeffs()):
            if c:
                out.append(f'(0,{11 ** i * 2 ** j},{c})')
    print(f'def shape{m} : Codes := {by_y(H)}')
    print(f'def reduction{m} : Combo := {lean(out)}')
    print(f"""
set_option maxHeartbeats 9000000 in
theorem projection{m} :
    modProof 29 (source fac{m}) (0,0,unpack 11 shape{m}) reduction{m} = true := by
  decide +kernel
""")


def frob(q):
    m = q.degree()
    k = {1: 6, 6: 18, 7: 42, 10: 50}[m]
    H, L, Z, V = conj(q)
    P = sorted((f for f, i in V.factor()[1]), key=lambda f: (f.degree(), packing(f)))
    assert len(P) == 3 and prod(P) == V
    print(f'def left{m} : Codes := {by_y(L)}')
    print(f'def right{m} : Codes := {by_y(Z)}')
    print(f'set_option maxHeartbeats 3000000 in\ntheorem norm{m} :')
    print(f'    normCheck fac{m} shape{m} left{m} right{m}')
    print('      ' + '\n      '.join((str(packing(f)) for f in P)) + ' = true := by decide +kernel\n')
    for j, f in enumerate(P):
        n = 29 ** k
        assert x.pow_mod(n, f) == x % f
        label = f'{m}_{j}'
        pairs = []
        while n > 1:
            s = x.pow_mod(n // 2, f) if n // 2 > 1 else x
            b, t = divmod(s * s * x ** (n % 2) - (x if n == 29 ** k else x.pow_mod(n, f)), f)
            assert t == 0
            pairs.append(f'({packing(s)},{packing(-b)})')
            n //= 2
        print(f'def steps{label} : HalfPowers := [\n  ' + ',\n  '.join(pairs) + ']\n')
        print(f"""set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem power{label} :""")
        print(f"""    verify (read 64 {packing(f)}) (29^{k}) indet steps{label} = true := by decide +kernel
""")
    print(f"""theorem roots{m} (h : Zeroes σ list37) (hr : eval σ rootEq = 0)
    (hq : eval σ (unpack 11 fac{m}) = 0) : value σ 11 ^ (29^{k} : ℕ) = value σ 11 :=
  projected projection{m} norm{m} power{m}_0 power{m}_1 power{m}_2 h hr hq
""")


def start():
    first(0)
    first(1)
    _, _, _, flat = setup(7, 5, 0)
    w = next((h for v, g, h in rref(flat, 25, key=lambda t: (-weight(t), t), proof=True) if v == (0, 0, 0, 5)))
    print(f'def flatRows : Combo := {combo(w, 4)}\n')
    print("""set_option maxHeartbeats 1200000 in
theorem flat_eq : modProof 29 flat (0,0,[(7^5,1)]) flatRows = true := by decide +kernel

theorem nonflat (h : KnownSeven f1 f2 f3 f4 f5 f6 f7 0 b c d e) (he : e ≠ 0) : False := by
  have ht : Check.eval (point b c d e 0) [(7^5,1)] = 0 := (flat_data h).modProof flat_eq
  rw [Check.eval,value_pow,value_prime _ (by decide : Nat.Prime 7)] at ht
  exact (pow_ne_zero 5 he) (by simpa [point,Check.eval] using ht)
""")

def render(name, previous, title, emit, check):
    path = Path("J2/Fourteen392") / (name+".lean")
    if previous is None:
        header = path.read_text().split("def flat8 :")[0]
    else:
        opens = "open Check" if name in ("SevenStep1","SevenStep2","SevenSpan") else "open Check Check.Packed"
        header = f"""module

public import J2.Fourteen392.{previous}

/-! # {title} -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Seven
{opens}

variable {{K : Type*}} [Field K] [CharP K 29] {{σ : ℕ → K}}

"""
    buf = StringIO()
    with redirect_stdout(buf):
        emit()
    content = header + buf.getvalue() + "\nend J2.Fourteen392.Seven\n"
    if check:
        if path.read_text() != content:
            raise ValueError(f"{path} is out of date")
    else:
        path.write_text(content)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true", help="compare with the existing Lean modules")
    check = cli.parse_args().check
    render("SevenBase", None, "", start, check)
    render("SevenStep1", "SevenBase", "七点方程的逐次消元之一", lambda: chain(1, 6), check)
    render("SevenStep2", "SevenStep1", "七点方程的逐次消元之二", lambda: chain(7, 19), check)
    render("SevenSpan", "SevenStep2", "七点方程的二次项参数所满足的二十四次方程", finish, check)
    render("SevenSplit", "SevenSpan\npublic import J2.Check.PackedFrobenius",
           "二十四次方程的四个因子与根坐标方程", factor, check)
    render("SevenShape", "SevenSplit", "在四个因子上分别恢复单根多项式",
           lambda: [proj(q) for q in fac], check)
    render("SevenShort", "SevenNorm", "一次与六次参数因子的单根周期",
           lambda: [frob(q) for q in fac[:2]], check)
    render("SevenLong", "SevenShort", "七次与十次参数因子的单根周期",
           lambda: [frob(q) for q in fac[2:]], check)


if __name__ == "__main__":
    main()
