#!/usr/bin/env python3
"""Generate witnesses for the two fourfold roots of the degree 392 track.

Use python-flint and run from the repository root. Only the normalization
factors and inverses go into the certificates. Trial.test computes the
entries, eliminates the rows and checks every witness in Lean.
"""
from contextlib import redirect_stdout
from math import comb
import re
from pathlib import Path
from generate392_chart import p, R, x, a3, c3, primitive, Jang, coeffs, word
from generate392_local import laws as original


def laws(c):
    for i, d, terms in original(c):
        for q, y in terms:
            yield (i, R(q) / d, y)


def stretch(u):
    a = [0] * (9 * u.degree() + 1)
    a[::9] = [int(t) for t in u.coeffs()]
    return R(a)


def setup(n, l):
    F, B, Z, u, v = primitive(n, l)
    assert (u, v) == (1, 0)
    z1 = Z.pow_mod(p ** l, F)
    J = Jang.compose_mod(Z, F)
    aa = R([]) if n == 1 else a3.compose_mod(B, F)
    bb = R([1]) if n == 1 else B
    cc = B if n == 1 else c3.compose_mod(B, F)
    L = [cc, bb, aa, R([int(n == 3)])]
    eta = x * stretch((B + Z).inverse_mod(F))
    f = stretch(F)
    h = sum(L) * cc.inverse_mod(F) % F
    assert x == h.pow_mod(7, F) * Jang.compose_mod(z1, F) * J.inverse_mod(F) * (B + Z).pow_mod(9, F) % F
    return (f, [stretch(u) for u in L], stretch(Z), stretch(z1), stretch(J), eta, stretch(h))


def matrix(n, l):
    f, L, z0, z1, J, eta, h = setup(n, l)

    def prod(A, B):
        return [sum((u * B[k - i] for i, u in enumerate(A) if 0 <= k - i < len(B)), R([])) % f for k in range(5)]

    def shift(A):
        return [sum((u * comb(i, k) for i, u in enumerate(A) if i >= k), R([])) % f for k in range(5)]

    def side(i, z):
        e = 2 * i - 1
        p2 = [R([1]), R([2 * e]), R([1])]
        a0 = shift(L) if i else L
        g = a0[0].inverse_mod(f)
        a0 = [u * g % f for u in a0]
        q = prod(p2, a0)
        a = prod(p2, q)
        assert a[0].is_one()
        ls = [[[] for j in range(2)], [[] for j in range(5)]]
        for c, li in zip('wu', ls):
            for k, v, y in laws(c):
                m = 8
                zc = v.compose_mod(z, f)
                for val, pw in re.findall('a (\\d)(?:\\^(\\d))?', y):
                    zc = zc * a[int(val)].pow_mod(int(pw or 1), f) % f
                if '*d' in y:
                    m = 7
                if '*w' in y:
                    m = int(y.split('*w ')[1])
                li[k].append((zc, m))
        rows = []
        for col in range(9):
            if col < 7:
                s = [R([])] * col + [eta if i else R([1])]
                if i:
                    s = shift(s)
                D = prod(q, s)
                diff = prod(a, [j * u for j, u in enumerate(D)])
                for j, r in enumerate(prod([(10 + 3 * k) * u for k, u in enumerate(a)], D)):
                    diff[j] -= r
                w = [3 * u % f for u in prod(a, diff)]
            else:
                w = [R([])] * 5
            d = (h.inverse_mod(f).pow_mod(2, f) * eta.pow_mod(4, f) % f if i else R([1])) if col == 7 else R([])
            vv = w + [R([]), R([]), d, R([int(col == 8)])]

            def ev(r):
                return sum((u * vv[k] for u, k in r)) % f
            rows.append([w[j] - ev(r) for j, r in enumerate(ls[0])] + [ev(r) for r in ls[1]])
        return rows
    a = side(0, z0)
    b = side(1, z1)
    m = []
    for i in range(9):
        if i < 4:
            row = [r[i % 2] for r in (a if i < 2 else b)] + [R([])] * 5
        else:
            u = eta.pow_mod(3, f)
            j = i - 4
            row = [(u * r[6 - j] + h * sum((comb(j, t) * s[6 - t] for t in range(j + 1)))) % f for r, s in zip(a, b)] + [u * int(j == k) for k in range(5)]
        m.append(row)
    return (f, L, J, m)


def mod_cubic(f, L):
    c, b, a = L[:3]

    def shift(q):
        r, s, t = q
        return [-c * t % f, (r - b * t) % f, (s - a * t) % f]

    def mul(q, r):
        x, y, z = q
        v = shift(r)
        return [(x * s + y * t + z * u) % f for s, t, u in zip(r, v, shift(v))]

    def pow3(q):
        return mul(q, mul(q, q))

    def pow4(q):
        u = mul(q, q)
        return mul(u, u)

    def symm(q):
        i, j, k = q
        l, m, n = v = shift(q)
        r, s, t = shift(v)
        return [(i + m + t) % f, (i * m + i * t + m * t - j * l - k * r - n * s) % f, (i * (m * t - n * s) + j * (r * n - l * t) + k * (l * s - m * r)) % f]

    def inv(q):
        i, j, k = q
        l, m, n = v = shift(q)
        r, s, t = shift(v)
        d = symm(q)[-1].inverse_mod(f)
        return [w % f * d % f for w in [m * t - n * s, k * s - j * t, j * n - m * k]]
    return (shift, mul, pow3, pow4, symm, inv)


def residual(n, l):
    f, L, J, M = matrix(n, l)
    M[4], M[5] = (M[5], M[4])
    M[6], M[7] = (M[7], M[6])
    for i in range(8):
        assert M[i][i].gcd(f).is_one()
        for k in range(i + 1, 9):
            for s in range(i + 1, 14):
                M[k][s] = (M[i][i] * M[k][s] - M[k][i] * M[i][s]) % f
    V = M[8][8:]
    y = (-V[0]).pow_mod(3, f)
    c, b, a = L[:3]
    fac = -J * c.pow_mod(4, f) / 12 % f
    if n == 1:
        D = (c * (c + 1)).pow_mod(4, f).inverse_mod(f)
        w = sum((z * (-c).pow_mod(k, f) for k, z in enumerate(V[1:]))) % f
        rem = (y - fac * D.pow_mod(4, f) * w.pow_mod(3, f)) % f
    else:
        sh, mul, cb, qt, symm, inv = mod_cubic(f, L)
        D = inv(mul(qt([R([]), R([-1]), R([1])]), [b, 2 * a, R([3])]))
        W = [R([])] * 3
        for v in V[:0:-1]:
            W = sh(W)
            W[0] += v
        s1, s2, s3 = symm([fac * z % f for z in mul(qt(D), cb(W))])
        u = y - s1
        dA = (u.pow_mod(3, f) + 27 * s3 - 27 * y * s2) % f
        dB = (9 * u * u - 27 * y * u) % f
        dC = 27 * u
        rem = (dA.pow_mod(3, f) + dB.pow_mod(3, f) * s3 + dC.pow_mod(3, f) * s3.pow_mod(2, f) - 3 * (dA * dB % f) * (dC * s3 % f)) % f
    piv = R([1])
    for i in range(8):
        piv = piv * M[i][i] % f
    return (piv.inverse_mod(f), rem.inverse_mod(f), [D, R([]), R([])] if n == 1 else D)


def compact(v):
    r = R([int(a) for a in v.coeffs()[::9]])
    assert stretch(r) == v
    return coeffs(r)


def trial(n, l):
    F, B, Z, _, _ = primitive(n, l)
    f, L, _, _, _, _, h = setup(n, l)
    piv, last, D = residual(n, l)
    print('module\n\npublic import J2.Fourteen392.Trial\npublic import J2.Fourteen392.Charts\n\n/-! # 两个四重根的九行证书\n\n由 tools/certificates/generate392_trial.py 生成。内核同时核验主元乘积与末行。\n-/\n\n@[expose] public section\nnamespace J2.Fourteen392.Place\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\nset_option exponentiation.threshold 20000\n')
    idx = f'{n}{l}'
    print(f'def trial{idx} : Trial where')
    for name, term in zip(['u', 'y', 'e', 'd', 'pivots', 'last'], [compact(L[0].inverse_mod(f)), compact(h.inverse_mod(f)), coeffs((B + Z).inverse_mod(F)), '⟨' + ','.join((compact(t) for t in D)) + '⟩', word(piv), word(last)]):
        print(f'  {name} := {term}')
    print(f'\ntheorem trial{idx}_test : trial{idx}.test chart{idx} = true := by\n  decide +kernel\n\nend J2.Fourteen392.Place')


def write(n, l):
    with Path(f'J2/Fourteen392/Trial{n}{l}.lean').open('w') as out, redirect_stdout(out):
        trial(n, l)
if __name__ == '__main__':
    for n in (1, 3):
        for l in range(4):
            write(n, l)
