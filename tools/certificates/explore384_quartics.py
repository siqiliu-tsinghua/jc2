"""Exact trial elimination for the final three diagrams of 384/25.

Run with Python and SymPy.  This is a design calculation, not a Lean proof.
The nonzero parameters are w, l, q.  See docs/lean-atlas384.md.
"""

import sympy as S

s, z, q, e, w, l = S.symbols("s z q e w l")
b, c, d, f, g, h, i, j = S.symbols("b c d f g h i j")
k, t, m, n, r, o, O, v0, v1, v2, v3 = S.symbols("k t m n r o O v0 v1 v2 v3")

# The coordinate s includes the last shear and translation.
X = (z*(1-z)*s**2 + s*(b*z-1-2*w) + c*z**3 + d*z**2 + f*z + g)
Y = (-w*(1-z)*s**2 + l*z**3*s + s*(h*z**2+i*z+j)
     + k*z**3 + t*z**2 + m*z + n)
V = (-w**2*s**2 - l**2*z**4 + s*(r*z**2+o*z+O)
     + v3*z**3 + v2*z**2 + v1*z + v0)
R = s + q*z + e
B = V - 2*R*Y + R**2*X
A = Y - R*X + z*B
H = X + 2*z*(Y-R*X) + z**2*B
D = Y**2 - X*V


def terms(p):
    return S.Poly(p, s, z).as_dict()


def solve(expr, var, factors):
    expr = expr.expand()
    lead = expr.coeff(var)
    assert not lead.has(var) and lead != 0
    assert lead.as_poly(*factors).length() == 1
    value = S.cancel(var - expr/lead)
    assert not value.has(var)
    return value.expand()


def det_rows():
    rows = terms(D + w**2*z*s**2*(s + q*z)**2)
    out = {}
    for layer, variables in enumerate([[r, v3, k, c], [o, v2, t, d], [O, v1, m, f]]):
        for offset, key in enumerate(variables):
            pos = 3-offset, 4-layer+offset
            out[key] = solve(rows[pos].xreplace(out), key, [l])
    for pos, val in rows.items():
        if sum(pos) >= 5:
            assert val.xreplace(out).expand() == 0
    return out


def jac_entry(left, right, a, b):
    return sum((k*(b+1) - j*(a+1))*v*right.get((a+1-k, b+1-j), 0)
               for (k, j), v in left.items())


def reduced_rows():
    det = det_rows()
    hh, dd, aa, bb = [terms(expr.xreplace(det)) for expr in [H, D, A, B]]
    known = {}

    def row(a, b):
        expr = jac_entry(hh, dd, a, b) - 3*w**2*jac_entry(aa, bb, a, b)
        for key, value in known.items():
            expr = expr.subs(key, value)
        return S.factor(expr)

    for a, b0, key in [(6, 4, j), (1, 9, g), (1, 8, n), (4, 6, v0)]:
        known[key] = solve(row(a, b0), key, [q, l, w])
    known[b] = v + 2*w + 1
    known[i] = u - h - l + e*w
    first = -2*(e*(v**2-1) + q*v**2 - 4*u*v)
    second = (2*h+l)*(v**2-1-4*w) + 2*l*v**2
    assert S.cancel(4*row(2, 7)/q**2 - q*second - l*first) == 0
    assert S.cancel(2*row(1, 7)/(l*q) - q*second - 2*l*first) == 0
    return [first, second, row(5, 4), row(5, 3), S.cancel(row(5, 2)/w),
            S.cancel(row(5, 1)/w**2), row(4, 3), row(4, 2)]


u, v, U = S.symbols("u v U")
variables = [h, l, u, q, U, e]
gap = v**2 - 4*w - 1


def cramer(rows):
    lhs, rhs = S.linear_eq_to_matrix(
        [eq.expand().subs(u**2, U) for eq in rows[:6]], variables)
    det = S.factor(lhs.det(method="domain-ge"))
    assert S.expand(det + 240*v*(v-1)*gap**2) == 0
    den = S.Poly(20*v*(v-1)*gap**2, v, w)
    vals = []
    for idx in range(len(variables)):
        mat = lhs.copy()
        mat[:, idx] = rhs
        num = S.cancel(mat.det(method="domain-ge") * den.as_expr() / det)
        vals.append(S.Poly(num, v, w))
    return den, vals


def substitute(expr, den, vals):
    pol = S.Poly(expr, *variables)
    degree = pol.total_degree()
    val = S.Poly(0, v, w)
    for exp, coef in pol.terms():
        term = S.Poly(coef, v, w) * den**(degree - sum(exp))
        for p, power in zip(vals, exp):
            term *= p**power
        val += term
    return val.clear_denoms()[1]


def check():
    rows = reduced_rows()
    for a in (0, 1):
        inv = S.symbols("iw iq il")
        rels = [eq.subs(v, a) for eq in rows]
        rels += [x*y-1 for x, y in zip(inv, [w, q, l])]
        basis = S.groebner(rels, e, h, l, u, q, w, *inv, order="grevlex")
        assert list(basis) == [1]

    # A zero gap in the second row would force v=0.
    den, vals = cramer(rows)
    tests = [u**2-U] + [S.rem(eq.expand(), rows[2].expand(), u) for eq in rows[6:]]
    polys = [substitute(eq, den, vals) for eq in tests]
    f0, f1, f2 = polys
    f2 = f2.exquo(S.Poly(w*v*(v-1)*gap**2, v, w))
    print("Bidegrees", [f.degree_list() for f in (f0, f1, f2)])
    results = [S.Poly(S.resultant(f.as_expr(), f2.as_expr(), w), v) for f in (f0, f1)]
    common = S.gcd(*results).monic()
    assert common == S.Poly(v**16*(v+1)**20*(v-1)**50, v, domain="QQ")
    residual = S.gcd(S.gcd(f0.eval(v, -1), f1.eval(v, -1)), f2.eval(v, -1))
    assert residual.monic().as_expr() == w**3
    print("All symbolic consistency checks passed.")


if __name__ == "__main__":
    check()
