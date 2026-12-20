#!/usr/bin/env python3
"""Build the eight univariate projections of the two quadruple roots.

Run from the repository root with python-flint. Lean checks each projection
in both directions by verifying the inverse and counting distinct roots.
"""
from pathlib import Path
from contextlib import redirect_stdout
from generate392_place import falls, powers, parameters, p, R, x, fl
p1, p3, a3, c3 = parameters(powers(*falls()))
ang = R([8, 16, 15, 4, 2]).monic()
Jang = R([332424, 318573, 90396, 47142]) / 160


def mul(u, v, f):
    w = [R([]) for _ in range(7)]
    for i, r in enumerate(u):
        for j, s in enumerate(v):
            w[i + j] += r * s
    for i in [6, 5, 4]:
        for j in range(4):
            w[i - 4 + j] -= int(ang[j]) * w[i]
    return tuple((v % f for v in w[:4]))


def pp(u, n, f):
    if n == 1:
        return u
    if n % 2:
        return mul(pp(u, n - 1, f), u, f)
    v = pp(u, n // 2, f)
    return mul(v, v, f)


def primitive(n, l, verbose=False):
    """Choose t = eta^9*(b+u*z+v)^9. Recover b and z in the power basis."""
    f = p1 if n == 1 else p3
    d = f.degree()

    def lift(y):
        return (y, R([]), R([]), R([]))

    def liftz(y):
        return tuple((R([int(y[i])]) for i in range(4)))

    def value(t):
        return [int(u[i]) for u in t for i in range(d)]
    b = lift(x)
    unit = lift(R([1]))
    z = liftz(x)
    z1 = x.pow_mod(p ** l, ang)
    j0 = Jang % ang
    j1 = Jang.compose_mod(z1, ang)
    h = (1 + x if n == 1 else 1 + a3 + x + c3) * (x if n == 1 else c3).inverse_mod(f) % f
    H = mul(lift(h.pow_mod(7, f)), liftz(j1 * j0.inverse_mod(ang) % ang), f)
    for u in range(1, 29):
        for v in range(29):
            factor = (x + v, R([u]), R([]), R([]))
            t = mul(H, pp(factor, 9, f), f)
            A = []
            y = unit
            for _ in range(4 * d):
                A.append(value(y))
                y = mul(y, t, f)
            M = fl.nmod_mat(A, p)
            if verbose:
                print(u, v, M.rank())
            if M.rank() == 4 * d:
                break
        else:
            continue
        break
    else:
        raise Exception('primitive')
    Mi = M.inv()

    def decode(obj):
        return R([int(v) for v in (fl.nmod_mat([value(obj)], p) * Mi).tolist()[0]])
    F = x ** (4 * d) - decode(y)
    assert F[0] and F.gcd(F.derivative()).is_one()
    B = decode(b)
    Z = decode(z)
    assert f.compose_mod(B, F).is_zero() and ang.compose_mod(Z, F).is_zero()
    return (F, B, Z, u, v)


def bits(a):
    return int.from_bytes(b''.join((int(z).to_bytes(8, 'little') for z in a)), 'little')


def word(f):
    return hex(bits(f.coeffs()))


def recip(f):
    m = f.degree()
    r = -f.reverse().inverse_mod(x ** m)
    return r.reverse(m - 1)


def coeffs(f):
    return '[' + ','.join((str(t) for t in f.coeffs())) + ']'


def chart(n, i):
    F, B, Z, u, v = primitive(n, i)
    assert (u, v) == (1, 0)
    CC = B if n == 1 else c3.compose_mod(B, F)
    inv = F.derivative().inverse_mod(F)
    jinv = (CC.pow_mod(7, F) * Jang.compose_mod(Z, F) % F).inverse_mod(F)
    name = f'chart{n}{i}'
    print(f'def {name} : Chart where')
    for nm, txt in zip(['big', 'i', 'f', 'reciprocal', 'pos', 'angle', 'dinv', 'jinv'], ['true' if n == 3 else 'false', i, coeffs(F - x ** F.degree()), coeffs(recip(F)), coeffs(B), coeffs(Z), word(inv), word(jinv)]):
        print(f'  {nm} := {txt}')
    print(f'\ntheorem {name}_test : {name}.test = true := by decide +kernel\n')


def charts():
    print('module\n\npublic import J2.Fourteen392.Chart\n\n/-! # 覆盖两种位置和四种角选择的一元参数\n\n由 tools/certificates/generate392_chart.py 生成。Chart.cover 用根数核验覆盖性。\n-/\n\n@[expose] public section\nnamespace J2.Fourteen392.Place\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\nset_option Elab.async false\n')
    for n in (1, 3):
        for i in range(4):
            chart(n, i)
    print('end J2.Fourteen392.Place')
if __name__ == '__main__':
    with Path('J2/Fourteen392/Charts.lean').open('w') as f, redirect_stdout(f):
        charts()
