"""Suggest the repeated squares and Bézout cofactors for J2.Check.noFixed."""
from flint import nmod_poly
from linear import literal, lean_list


def terms(coeffs):
    return [(2**i, int(a)) for i, a in enumerate(coeffs) if a]


def certificate(coeffs, prime, n):
    x = nmod_poly([0,1],prime)
    f = nmod_poly(coeffs,prime)
    chain = []
    r = x
    for bit in bin(prime**n)[3:]:
        q, s = divmod(r*r*(x if bit == '1' else 1),f)
        chain.append((terms(r), terms(q)))
        r = s
    g, a, b = (r-x).xgcd(f)
    assert g == 1
    return terms(r), terms(a), terms(b), chain[::-1]


def witnesses(coeffs, prime, rule='rule'):
    assert coeffs[-1] == 1
    text = f"def {rule} : Check.Sum := {literal([(f'2^{i}',a) for i,a in enumerate(coeffs) if a])}\n"
    for i in range(1, (len(coeffs)-1)//2+1):
        r, a, b, chain = certificate(coeffs, prime, i)
        text += f"""
def squares{i} : Check.Chain := {lean_list(chain)}

theorem fixed{i} : noFixed {prime} {i} {rule}
    {literal(r)} {literal(a)} {literal(b)} squares{i} = true := by
  decide +kernel
"""
    return text
