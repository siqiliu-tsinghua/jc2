#!/usr/bin/env python3
"""Generate the characteristic 29 position certificates for the two quadruple roots.

The code only constructs witnesses. Lean checks the coefficient equations,
every row operation and the change to powers of the linear coefficient.
Run with python-flint from the project root.
"""
from pathlib import Path
from contextlib import redirect_stdout
from math import prod
import flint as fl
from itertools import product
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
d = (1, 2, 3)


def weight(a):
    return weights(a, d)


def deg(f):
    return max(map(weight, f.monoms()))


def order(t):
    return (-weight(t), t[::-1])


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
T = fl.fmpz_mod_mpoly_ctx.get(('a', 'b', 'c'), p)
a, b, c = T.gens()


def pos(L, m):
    D = [T.constant(1)]
    for k in range(1, len(L) + m):
        D.append((sum(((5 * i - 2 * k) * L[i] * D[k - i] for i in range(1, min(k + 1, len(L))))) + sum(((9 + 2 * k - 5 * i) * L[i] * D[k - 1 - i] for i in range(min(k, len(L)))))) * pow(2 * k, -1, p))
    return (D[:m + 1], D[m + 1:])
L = [T.constant(1), a, b, c]
D, F = pos(L, 8)


def mini(H):
    P = {v for v, f, h in H}
    return [(v, f, h) for v, f, h in H if not any((tuple((j - int(i == k) for i, j in enumerate(v))) in P for k in range(len(d))))]
ROOT = Path('J2/Fourteen392')


def header(name, dep):
    print(f'module\n\npublic import J2.Fourteen392.{dep}\n\n/-! # {name}\n\n由 tools/certificates/generate392_place.py 生成。每组行运算用内核验证。\n-/\n\n@[expose] public section\nnoncomputable section\nnamespace J2.Fourteen392.Place\nopen Polynomial Check\n\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\nvariable {{K : Type*}} [Field K] [CharP K 29] {{σ : ℕ → K}} {{L : K[X]}}\n')


def lean(xs):
    return '[' + ','.join(xs) + ']'
primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def keyval(t):
    return prod((m ** i for m, i in zip(primes, t)))


def term(t):
    return '*'.join((f'{m}^{i}' for m, i in zip(primes, t) if i)) or '1'


def pol(g, pretty=False):
    return lean((f'({(term(t) if pretty else keyval(t))},{v})' for t, v in sorted(g.terms(), key=lambda k: keyval(k[0]))))


def combo(h, l):
    return lean((f'({l - 1 - i},{keyval(a)},{v})' for (i, a), v in h))


def write(name, body):
    with (ROOT / (name + '.lean')).open('w') as f, redirect_stdout(f):
        body()
        print('\nend J2.Fourteen392.Place')


def start(n, m, title):
    """Lift the layers over Z, keep the unknown coefficients of D separate."""
    B = fl.fmpz_mpoly_ctx.get(tuple('abc') + tuple((f'd{i}' for i in range(1, m + 1))))
    I = B.constant(1)
    l = [I, *B.gens()[:n]]
    ds = [I, *B.gens()[3:]]
    r = n + m
    A, Z = pos(L[:n + 1], m)
    rows = []
    eqs = []
    prfs = []
    for k in range(1, r + 1):
        eq = B.constant(0)
        prf = [(k - 1, 1, -pow(2 * k, -1, p) % p)]
        for i in range(n + 1):
            for j, u in [(k - i, 29 + 2 * k - 5 * i), (k - 1 - i, 5 * i - 9 - 2 * k)]:
                if 0 <= j <= m:
                    eq += u * l[i] * ds[j]
                if 0 < j < k:
                    prf.append((r + j - 1, (1, 2, 3, 5)[i], -u * pow(2 * k, -1, p) % p))
        rows.append(pol(eq, True))
        f = (A + Z)[k]
        v = [(keyval(t), int(z)) for t, z in f.terms()]
        if k <= m:
            v.append((primes[k + 2], -1))
        eqs.append(lean((f'({t},{z})' for t, z in sorted(v))))
        prfs.append(lean((f'({r + k - 2 - i},{v},{c})' for i, v, c in prf if c)))
    print(f'namespace {title}')
    print()
    for i, v in enumerate(rows, 1):
        print(f'def row{i} : Check.Sum := {v}')
    print()
    print('def input : List Check.Sum := ' + lean((f'row{i}' for i in range(r, 0, -1))))
    print('def list0 := input')
    for k, (f, h) in enumerate(zip(eqs, prfs), 1):
        print(f'def eq{k} : Check.Sum := {f}')
        print(f'def list{k} := eq{k} :: list{k - 1}')
        print(f'theorem ok{k} : modProof 29 list{k - 1} (0,0,eq{k}) {h} = true := by decide +kernel\n')
    print('def base : List Check.Sum := ' + lean((f'eq{i}' for i in range(r, m, -1))) + '\n')
    print('theorem recurrence (h : Zeroes σ input) : Zeroes σ base := by')
    for k in range(1, r + 1):
        print(f'  have h := step h ok{k}')
    print('  intro f hf')
    print(f'  exact h f (show f ∈ base ++ list{m} from List.mem_append_left _ hf)')
    print()
    print(f'theorem data (h : Positions {n} {m} L) :')
    print('    ∃ σ : ℕ → K, ' + ' ∧ '.join((f'σ {primes[i]} = L.coeff {n - 1 - i}' for i in range(n))) + ' ∧ Zeroes σ base := by')
    print('  obtain ⟨D,κ,hm,hd,_,hh⟩ := h.base')
    print('  have hl := h.degree')
    print(f'  have hf : L.coeff {n} = 1 := by rw [← hl,coeff_natDegree,h.monic.leadingCoeff]')
    print(f'  have hg : D.coeff {m} = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]')
    print(f"  have hf' (j) (hj : {n} < j) : L.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)")
    print(f"  have hg' (j) (hj : {m} < j) : D.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)")
    pts = [(primes[i], f'L.coeff {n - 1 - i}') for i in range(n)] + [(primes[i + 3], f'D.coeff {m - 1 - i}') for i in range(m)]
    print('  let σ : ℕ → K := fun i =>')
    for j, v in pts[:-1]:
        print(f'    if i = {j} then {v} else')
    print('    ' + pts[-1][1])
    print('  refine ⟨σ,' + 'rfl,' * n + 'recurrence ?_⟩')
    print('  have h0 : Zeroes σ [] := by simp [Zeroes]')
    for i in range(1, r + 1):
        print(f'  have he : Check.eval σ row{i} = 0 := by')
        print(f'    have hr := paired_layer hh {r - i}')
        leanS = ['hf', 'hg', "hf'", "hg'"]
        print('    norm_num [layer,Finset.sum_range_succ,' + ','.join((v for v, u in zip(leanS, [n, m, n + 1, m + 1]) if r - i + 1 >= u)) + '] at hr')
        vp = [j for j, v in pts if any((k + f'{j}^' in rows[i - 1] for k in '(*'))]
        attrs = []
        if '(1,' in rows[i - 1]:
            attrs.append('value_one')
        if '*' in rows[i - 1]:
            attrs.append('value_mul')
        print(f'    simp only [row{i},Check.eval,' + ','.join(attrs + ['value_pow']) + ',')
        print('      ' + ',\n      '.join((f'value_prime _ (by decide : Nat.Prime {j})' for j in vp)) + ']')
        print('    norm_num [σ]\n    linear_combination hr')
        print(f'  have h{i} := h{i - 1}.cons he')
    print(f'  exact h{r}\n\nend {title}')


def layers():
    header('由近组位置方程得到一元或三元方程', 'Place')
    start(1, 5, 'Single')
    print()
    start(3, 8, 'Three')
if __name__ == '__main__':
    write('PlaceRows', layers)
