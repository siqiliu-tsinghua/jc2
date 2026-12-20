"""Exact angular expansion at each fourfold root of the degree 392 case.

Each record is an integer linear combination of the input rows modulo the
angle quartic. Check.extension redoes substitutions and tests divisibility.
"""
from pathlib import Path

import flint

from linear import clear, combine, expand, literal, lean_list
from generate360_orbit import rows, slot, pa, ep, key, jac

OUT = Path(__file__).resolve().parents[2] / 'J2' / 'Fourteen392'
Q = flint.fmpq_poly
X = Q([0, 1])
H = Q([8, 16, 15, 4, 2])
fourth = slot(0, 18)


def terms(n):
    s = rows(n)
    if n == 4:
        s[44] = [(slot(i, 36+j), slot(4-i, 7+4-j), 1)
                 for i in range(5) for j in range(5) if 3*(4-j) <= 16+4-i]
        s[44] += [(slot(i, 30+j), slot(4-i, 30+4-j), -1)
                  for i in range(5) for j in range(5)]
        s[44] += [(fourth, 1, -1)]
    return s


def collect(poly):
    out = {}
    for m, a in poly.items():
        z = Q([a])
        while m % key == 0:
            m //= key
            z *= X
        combine(out, 1, {m: z % H})
    return out


def flatten(poly):
    return {m*key**i: a for m, p in poly.items()
            for i, a in enumerate(p.coeffs()) if a}


def axpy(p, scale, q):
    for m, a in q.items():
        v = p.get(m, 0) + (scale*a) % H
        if v:
            p[m] = v
        else:
            p.pop(m, None)


def solve():
    db = []
    blocks = []

    def batch(n, js, targets):
        coords, system = [], []
        for j in js:
            d, p = expand(db, terms(n)[j])
            q = collect(p)
            if q:
                system.append((q, {len(coords): Q([1])}))
                coords.append((n, j, d))
        fresh = []
        certs = []
        for i, x in enumerate(targets):
            k = next((k for k in range(i, len(system)) if x in system[k][0]), None)
            if k is None:
                raise ValueError(n, i, x, list(targets), system[i:i+1])
            system[k], system[i] = system[i], system[k]
            row, c = system[i]
            g, s, _ = row[x].xgcd(H)
            assert g == 1
            for p in row, c:
                for y in p:
                    p[y] = p[y]*s % H
            for p, q in system:
                if p is not row and x in p:
                    t = -p[x]
                    axpy(p, t, row)
                    axpy(q, t, c)
        for x, (row, c) in zip(targets, system):
            assert row.pop(x) == 1
            d, f = clear(flatten({k: -a for k, a in row.items()}))
            fresh.append((x, d, f))
            den, lin = clear({(j, key**i): -a*d for j, poly in c.items()
                              for i, a in enumerate(poly.coeffs()) if a})
            certs.append((den, [(j, m, a) for (j, m), a in sorted(lin.items())]))
        assert all(not p for p, _ in system[len(targets):])
        used = sorted({j for d, c in certs for j, m, a in c})
        blocks.append((n, [coords[j] for j in used], fresh, [
            (d, [(used.index(j), m, a) for j, m, a in c]) for d, c in certs]))
        db[:0] = fresh

    def powers(i, j):
        return [16+k+offset for offset in (0, 6) for k in range(i, j)]

    def squares(n, i, j):
        return [slot(n, k+14) for k in powers(i, j)]

    batch(0, [46, 47, 48], [slot(0, 42), pa, ep])
    batch(0, [49, 50], [slot(0, 1), slot(0, 2)])
    batch(0, [51, 52, 40], [slot(0, 3), slot(0, 4), slot(0, 43)])
    batch(0, [41], [slot(0, 0)])
    batch(0, [42], [slot(0, 7)])
    batch(0, [1, 2, 3, 4, 5, 9], [slot(0, j) for j in range(8, 13)] + [jac])
    batch(0, [*range(12, 16), *powers(0, 5)], [slot(0, j) for j in range(14, 18)]
          + squares(0, 0, 5))
    for n in range(1, 5):
        batch(n, [40, 41, 42], [slot(n, j) for j in (43, 0, 7)])
        unknowns = [*range(1 if n == 1 else 2, (12+n)//3+1),
                    *range(8, 8+(16+n)//3), *range(14, 18)]
        batch(n, [*range(1, 16), *powers(0, n+1), 44],
              [slot(n, j) for j in unknowns] + squares(n, 0, n+1))
        if n < 4:
            batch(n, powers(n+1, 5), squares(n, n+1, 5))
    return blocks, {m: (d, p) for m, d, p in db}

def write_stages(blocks):
    from linear import split_extension
    facts = []
    prev = 'seed'
    index = 1
    offset = 0
    for n in range(5):
        imp = 'Rows' if n == 0 else f'Jet{n-1}'
        body = f"""module

public import J2.Fourteen392.{imp}{chr(10)+'import J2.Check.RelationBlocks' if n >= 3 else ''}

/-! # 四重根局部消元，第 {n} 阶。由 tools/certificates/generate392_jet.py 生成。 -/

@[expose] public section
namespace J2.Fourteen392.Jet
open Check

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option Elab.async false
"""
        if n == 0:
            body += f"""
def seed : Book := {literal([(0, 1, {key**i: a for i,a in enumerate([8,16,15,4,2])})])}
"""
        start = index
        for order, coords, f, cert in blocks:
            if n != order:
                continue
            tag = f'step{index}'
            witness, proof = '', '  decide +kernel'
            if n >= 3 and len(f) > 6:
                ps = [expand(facts, terms(i)[j])[1] for i, j, _ in coords]
                witness, proof = split_extension(tag+'Rows', ps, len(f), 5, 4 if n == 3 else 3)
            facts[:0] = f
            body += f"""
def {tag}Lines : Lines := {literal(coords)}
def {tag}New : Book := {lean_list(f)}
def {tag}Proof : List Cert := {lean_list(cert)}
{witness}
theorem {tag}Ok : extension panelRows {prev} {offset} {tag}Lines {tag}New {tag}Proof = true := by
{proof}

def {tag} := {tag}New ++ {prev}
"""
            index += 1
            offset += len(f)
            prev = tag
        body += f"""
theorem solved{n} {{K : Type*}} [Field K] [CharZero K] {{σ : ℕ → K}}
    (hs : Solution σ panelRows) (hr : Holds σ seed) : Holds σ {prev} := by
"""
        if n > 0:
            body += f'  have h{start-1} := solved{n-1} hs hr\n'
        for i in range(start, index):
            old = 'hr' if i == 1 else f'h{i-1}'
            body += f'  have h{i} : Holds σ step{i} := hs.extend {old} step{i}Ok\n'
        body += f'  exact h{index-1}\n\nend J2.Fourteen392.Jet\n'
        (OUT/f'Jet{n}.lean').write_text(body)

def write_laws(db):
    # Keep the denominators on the left for later transport to residue fields.
    names = {slot(n, 42): (f'fi {n}', f'a {n}') for n in range(1, 5)}
    names.update({slot(n, 1): (f'pi {n} 1', f'w {n}') for n in range(2, 5)})
    names[fourth] = ('li 0 0', 'd')

    def factors(m, raw):
        out = []
        for x, (symbol, var) in [*names.items(), (key, ('key', 'z'))]:
            k = 0
            while m % x == 0:
                m //= x
                k += 1
            if k:
                out.append((symbol if raw else var) + (f'^{k}' if k > 1 else ''))
        assert m == 1
        return out

    def syntax(m):
        return '*'.join(factors(m, True)) or '1'

    def expr(x, t):
        chunks = []
        for m, coef in sorted(collect(db[x][1]).items()):
            c = ' + '.join(str(int(a)) + ('*z' if i else '') + (f'^{i}' if i > 1 else '')
                           for i, a in enumerate(coef.coeffs()) if a).replace(' + -', ' - ')
            line = [f'({c})'] + factors(m, False)
            if t and all(m % x for x in [fourth, *(slot(n, 1) for n in range(2, 5))]):
                line.append('t')
            chunks.append('*'.join(line))
        return ' +\n      '.join(chunks)

    code = """module

public import J2.Orbit360.AngleRoot

/-! # 两个四重根通用的线性局部方程。由 tools/certificates/generate392_jet.py 生成。 -/

@[expose] public section
namespace J2.Fourteen392
open Orbit360
variable {K : Type*} [Field K]

"""
    code += f"""def angleJ (z : K) := {expr(jac, False)}
"""
    for ch, size, j in [('w', 2, 1), ('u', 5, 17)]:
        forms = [slot(n, j) for n in range(size)]
        code += f'\ndef {ch}Div : ℕ → ℕ\n'
        code += ''.join(f'  | {n} => {db[x][0]}\n' for n, x in enumerate(forms))
        code += '  | _ => 1\n'
        args = '(a : ℕ → K)' if ch == 'w' else '(a w : ℕ → K) (d : K)'
        code += f'\ndef {ch}Law (z t : K) {args} : ℕ → K\n'
        code += ''.join(f'  | {n} => {expr(x, True)}\n' for n, x in enumerate(forms))
        code += '  | _ => 0\n'
    code += """
structure LinearJet (z J t d : K) (a w u : ℕ → K) : Prop where
  root : angle z = 0
  last : 160*J = angleJ z
  first : ∀ n ≤ 1, (wDiv n:K)*w n = wLaw z t a n
  ratio : ∀ n ≤ 4, (uDiv n:K)*u n = uLaw z t a w d n

end J2.Fourteen392
"""
    (OUT/'Laws.lean').write_text(code)
    code = """module

public import J2.Fourteen392.Jet4
public import J2.Fourteen392.Laws
import J2.Check.Target

/-! # 读取局部消元的线性结果。由 tools/certificates/generate392_jet.py 生成。 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Jet
open Polynomial Check Orbit360 Orbit360.Board

variable {K : Type*} [Field K] [CharZero K] {E G U : Plane K} {F : K[X]}
    {J z p e d : K} {σ : ℕ → K}

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

omit [CharZero K] in
theorem seed_ok (hr : angle (value σ key) = 0) : Holds σ seed := by
  intro f hf
  simp only [seed,List.mem_singleton] at hf
  subst f
  change Check.eval σ [(1,8),(key,16),(key^2,15),(key^3,4),(key^4,2)] = 0
  simp only [Check.eval,value_one,value_pow]
  unfold angle at hr
  push_cast
  linear_combination hr

"""
    reads = 'Reads σ E G U (vertical (C d)) 0 F 0 J z p e'
    fields = [(jac, 'Board.jac', 'last', '160*J = angleJ z', 'angleJ')]
    for n in range(2):
        fields.append((slot(n, 1), f'pi {n} 1', f'first{n}',
                       f'(wDiv {n}:K)*entry E {n} 1 = wLaw z 1 F.coeff {n}', 'wDiv,wLaw'))
    for n in range(5):
        fields.append((slot(n, 17), f'ui {n} 3', f'ratio{n}',
                       f'(uDiv {n}:K)*entry U {n} 3 =\n      uLaw z 1 F.coeff (fun i => entry E i 1) d {n}',
                       'uDiv,uLaw'))
    for x, name, tag, target, defs in fields:
        den, poly = db[x]
        pairs = ',\n      '.join(f'({syntax(m)},{v})' for m,v in sorted(poly.items()))
        rules = ['h.zv']
        if x == jac:
            rules.append('h.jv')
        for k in range(5):
            if x == slot(k, 17):
                rules.append(f'h.first {k} (by decide) 3 (by decide)')
            if x == slot(k, 1) or any(m % slot(k, 1) == 0 for m in poly):
                rules.append(f'h.left {k} (by decide) 1')
            if any(m % slot(k, 42) == 0 for m in poly):
                rules.append(f'h.base {k} (by decide)')
        if any(m % fourth == 0 for m in poly):
            rules += ['h.second 0 (by decide) 0 (by decide)',
                      'show entry (vertical (C d)) 0 0 = d by rw [entry,← border_coeff,border_vertical,coeff_C_zero]']
        rules.insert(0, 'value_one' if 1 in poly else 'value_mul')
        rs = ',\n    '.join(rules)
        code += f"""omit [CharZero K] in
theorem {tag} (h : {reads}) (hh : Holds σ step18) :
    {target} := by
  have hx := hh.lookup ({name})
  have hlookup : Check.lookup ({name}) step18 = ({den},[{pairs}]) := by decide +kernel
  rw [hlookup] at hx
  simp only [Check.eval,value_pow,
    {rs}] at hx
  simp only [{defs}]
  push_cast at hx ⊢
  linear_combination -hx

"""
    code += """theorem law (hp : Panel E G U J d F) (hl : Lead E G J z p e)
    (hf : F.coeff 0 = 1) :
    LinearJet z J 1 d F.coeff (fun i => entry E i 1) (fun i => entry U i 3) := by
  have h := hp.wiring (vertical (C d)) z p e
  have hs := panel_solution h hp hl hf
  have hh := solved4 hs (seed_ok (by rw [h.zv]; exact hl.root))
  refine ⟨hl.root,last h hh,fun i hi => ?_,fun i hi => ?_⟩
  · interval_cases i
    · exact first0 h hh
    exact first1 h hh
  interval_cases i
  · exact ratio0 h hh
  · exact ratio1 h hh
  · exact ratio2 h hh
  · exact ratio3 h hh
  exact ratio4 h hh

end J2.Fourteen392.Jet
"""
    (OUT/'JetRead.lean').write_text(code)


if __name__ == '__main__':
    blocks, db = solve()
    write_stages(blocks)
    write_laws(db)
