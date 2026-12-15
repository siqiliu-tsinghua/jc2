"""Force D_7^6 in the moving-center case of the two sevenfold roots.

Use the linear relation to remove a coordinate. Then solve the remaining
degree-six system over F_5189[r]/(r^17-kappa), using only invertible
pivots. Lift the result and include the multiple of r^17-kappa so that
the Lean kernel checks an ordinary polynomial identity for each pair.
"""
from itertools import combinations_with_replacement
from math import prod

from generate228_linear import X, first_book, labels, layout, out, p
from generate228_squares import at_endpoints, kappa, one, pack, quadrics, zero
from linear import lean_list

names = layout(True)[0]
d, u, fifth, sixth, seventh = xs = [labels[38], names[16], *names[22:25]]
first = {lab: row for lab, _, row in first_book(True)[0]}


def equations(i, j):
    subs, left, right = at_endpoints(i, j, first)
    line = {m: left[m]+right[m] for m in xs}
    quad = [subs(q) for q in quadrics("full", True)]
    denominator = (1-X)**2 * (1+554*X+1220*X**2)
    inv_cube = denominator.inverse_series_trunc(5)**3
    # Only degrees 0..4 of the reversed first row enter the cubic.
    rev = [subs(first[names[k]]) if k < 22 else {names[k]: one}
           for k in range(24, 19, -1)]
    cube = {}
    for a in range(5):
        for b in range(5-a):
            for c in range(5-a-b):
                factor = int(inv_cube[4-a-b-c])
                for m, x in rev[a].items():
                    for n, y in rev[b].items():
                        for t, z in rev[c].items():
                            r = m*n*t
                            cube[r] = cube.get(r, zero) + factor*x*y*z
    return [line] + quad + [cube]


def monomials(variables, n):
    return [prod(t) for t in combinations_with_replacement(variables, n)]


def solve(i, j):
    rows = equations(i, j)
    modulus = X**17 - kappa(i, j)

    def invert(x):
        gcd, coef, _ = x.xgcd(modulus)
        return coef if gcd == one else None

    lead = next(m for m in (u, fifth, sixth, d) if invert(rows[0][m]) is not None)
    factor = invert(rows[0][lead])
    variables = [m for m in xs if m != lead]

    def reduce_coeffs(q):
        reduced = {m: z % modulus for m, z in q.items() if z}
        return {m: z for m, z in reduced.items() if z}

    def eliminate(q):
        q = reduce_coeffs(q)
        extra = {}
        while any(m % lead == 0 for m in q):
            m = next(m for m in q if m % lead == 0)
            t = m // lead
            z = (-q[m]*factor) % modulus
            extra[t] = extra.get(t, zero) + z
            for n, b in rows[0].items():
                q[t*n] = q.get(t*n, zero) + z*b
            q = reduce_coeffs(q)
        return q, reduce_coeffs(extra)

    def subtract(a, b, t):
        for m, v in b.items():
            val = (a.get(m, zero) - t*v) % modulus
            if val:
                a[m] = val
            else:
                a.pop(m, None)

    width = len(monomials(variables, 6))
    pivots = {}
    for idx, order in enumerate((2, 2, 2, 3), start=1):
        eq, _ = eliminate(rows[idx])
        for t in monomials(variables, 6-order):
            q = {m*t: v for m, v in eq.items()}
            combo = {(idx, t): one}
            for m, (row, ops) in pivots.items():
                if m in q:
                    k = q[m]
                    subtract(q, row, k)
                    subtract(combo, ops, k)
            for m in sorted(q):
                inv = invert(q[m])
                if inv is not None:
                    break
            else:
                continue
            pivots[m] = ({n: (z*inv) % modulus for n, z in q.items()},
                         {n: (z*inv) % modulus for n, z in combo.items()})
            if len(pivots) == width:
                break
    q = {seventh**6: one}
    combo = {}
    for m, (row, ops) in pivots.items():
        if m in q:
            k = q[m]
            subtract(q, row, k)
            subtract(combo, ops, k)
    assert not q, (i, j, len(pivots), len(q))

    # Restore the deleted coordinate and then lift the coefficient ring.
    total = {seventh**6: one}

    def add(idx, t, z):
        for m, v in rows[idx].items():
            total[t*m] = total.get(t*m, zero) + z*v

    for (idx, t), z in combo.items():
        add(idx, t, z)
    rem, extra = eliminate(total)
    assert not rem
    for t, z in extra.items():
        combo[(0, t)] = z
        add(0, t, z)
    sol = [(idx+1, t, pack(z)) for (idx, t), z in combo.items() if z]
    for m, z in total.items():
        multiple, rem = divmod(-z, modulus)
        assert not rem
        if multiple:
            sol.append((0, m, pack(multiple)))
    return sol


def block(i):
    table = lean_list([solve(i, j) for j in range(5)])
    return f"""
def table{i} : List Multipliers := {table}

theorem check{i} (j : Fin 5) : check {i} j (table{i}[j.val]?.getD []) = true := by
  revert j
  decide +kernel
"""


def generate():
    buf = """module

public import J2.MovingSeven.Narrow

/-! # Sixth-power identities for all pairs of endpoint parameters

Generated by tools/certificates/generate300_moving.py. -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Check.Packed Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
"""
    for i in range(5):
        buf += block(i)
    buf += """
theorem certificates (i j : Fin 5) : ∃ l, check i j l = true := by
  fin_cases i
"""
    for i in range(5):
        buf += f"  · exact ⟨_,check{i} j⟩\n"
    buf += """
theorem Upper.impossible {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f : Polynomial K} {J z : K} (h : Upper P Q f J z) : False :=
  h.eliminate certificates

end J2.MovingSeven
"""
    (out.parent / "MovingSeven/Certificates.lean").write_text(buf)


if __name__ == "__main__":
    generate()
