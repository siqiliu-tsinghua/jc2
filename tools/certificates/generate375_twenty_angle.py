"""Degree 375, order 20. Modular angular calculations at 53.

The degree-five defect gives five weighted unknowns. The first nine
Euler equations determine the coefficients recursively. A finite
homogeneous elimination cancels only the leading defect coefficient.
After normalizing the weight-one parameter, four further linear
relations determine the Frobenius action.

Only the small polynomial identities and the repeated squarings are
exported. Lean checks the identities and their use in the field.
"""

from collections import deque
from functools import cache
from pathlib import Path

import flint

from linear import literal, lean_list, grouped_cuts
from macaulay import monomials
from reduction import PRIMES, code, factors
from saturate import chunks

P = 53
LABELS = PRIMES[:5]
WEIGHTS = (1, 2, 3, 4, 5)
OUT = Path(__file__).resolve().parents[2] / 'J2' / 'Twenty375' / 'Angular'


def euler():
    """Solve the defect identity and the original angular bracket together."""
    ctx = flint.nmod_mpoly_ctx.get(['a', 'b', 'c', 'd', 'e'], P)
    defect = [ctx.constant(1), *ctx.gens()]
    f, g, u = [[ctx.constant(1)] for _ in range(3)]
    eqs = []
    for i in range(1, 23):
        # 22 G = F (22 D + radial D) - 3 D radial F
        v = sum((22+j-3*(i-j))*f[i-j]*defect[j] for j in range(1, min(5, i)+1))
        v *= pow(22, -1, P)
        eq = sum((5*j-2*i)*f[j]*g[i-j] for j in range(1, i)) - 2*i*v
        t = -eq*11*pow(i*(11+3*i), -1, P) if i <= 9 else ctx.constant(0)
        f.append(t)
        g.append(v+(22-3*i)*t*pow(22, -1, P))
        if i <= 6:
            u.append(g[i]-sum(f[j]*u[i-j] for j in range(1, i+1)))
        if 10 <= i <= 19:
            eqs.append(eq)
    assert not any(g[14:]) and eq == f[9]*g[13]

    def sparse(q):
        return {code(k): int(c) for k, c in q.to_dict().items()}

    return [[sparse(q) for q in row] for row in (defect, f[:10], g[:14], u, eqs)]


@cache
def order(m):
    exps = tuple(factors(m, 5))
    return sum(i*a for i, a in enumerate(exps, 1)), -exps[-1], tuple(-a for a in reversed(exps[:-1]))


def degree(q):
    return order(next(iter(q)))[0]


def insert(total, factor, p):
    for m, v in p.items():
        val = (total.get(m, 0)+v*factor) % P
        if val:
            total[m] = val
        else:
            total.pop(m, None)


def shift(c, k, q):
    return {m*k: (c*x) % P for m, x in q.items() if x % P}


def shift_proof(c, k, q):
    return {(i, m*k): (c*x) % P for (i, m), x in q.items() if x % P}


def verify(ps, steps):
    tmp = list(ps)
    for s, r, h in steps:
        total = shift(-1, s, r)
        for (i, m), c in h.items():
            insert(total, c, shift(1, m, tmp[i]))
        assert not total
        tmp.append(r)


def saturation(ps, cap):
    """Variant of saturate.search keeping the entire homogeneous basis."""
    work = [deque() for _ in range(cap+1)]
    for i, p in enumerate(ps):
        work[degree(p)].append((p.copy(), {(i, 1): 1}))
    pivots, steps = {}, []
    while any(work):
        n = next(i for i, v in enumerate(work) if v)
        p, rel = work[n].popleft()
        for es in sorted(monomials(n, WEIGHTS), key=lambda u: u[::-1]):
            m = code(es)
            if m not in p:
                continue
            t = LABELS[-1]**es[-1]
            lo = m//t
            if lo in pivots:
                r, h = pivots[lo]
                scale = p[m]
                insert(p, -scale, shift(1, t, r))
                insert(rel, -scale, shift_proof(1, t, h))
        if not p:
            continue
        lead = max(p, key=order)
        base = LABELS[-1]**(-order(lead)[1])
        lead0 = lead//base
        v = pow(p[lead], -1, P)
        rel = shift_proof(v, 1, rel)
        p = {m//base: (x*v) % P for m, x in p.items()}
        if base != 1:
            steps.append((base, p, rel))
            rel = {(len(ps)+len(steps)-1, 1): 1}
        pivots[lead0] = p, rel
        if lead0 == 1:
            break
        k = degree(p)
        for i, x in enumerate(LABELS[:-1], 1):
            if k+i <= cap:
                work[k+i].append((shift(1, x, p), shift_proof(1, x, rel)))
    verify(ps, steps)
    return steps


def relations(ps, n, k):
    """Project weight n onto polynomials linear in the k-th parameter."""
    x = LABELS[k-1]
    basis = [[2**(n-2*j-k*a)*3**j*x**a for j in range((n-k*a)//2+1)] for a in [0, 1]]
    sup = set(basis[0]+basis[1])
    cols = sorted(map(code, monomials(n, WEIGHTS)), key=lambda v: (v in sup, order(v)))
    mat, info = [], []
    for i, p in reversed(list(enumerate(ps))):
        for es in monomials(n-degree(p), WEIGHTS):
            m = code(es)
            q = shift(1, m, p)
            mat.append([q.get(c, 0) for c in cols])
            info.append((i, m))
    reduced, rank = flint.nmod_mat(mat, P).rref()
    sel = []
    for i in reversed(range(rank)):
        q = {c: int(reduced[i, j]) for j, c in enumerate(cols) if reduced[i, j]}
        if q.keys() <= sup:
            pols = [flint.nmod_poly([q.get(t, 0) for t in line], P) for line in basis]
            sel.append((q, *pols))
    return cols, mat, info, sel


def proof(cols, mat, info, q):
    aug = flint.nmod_mat([*mat, [q.get(x, 0) for x in cols]], P).transpose()
    reduced, rank = aug.rref()
    h = {}
    for i in range(rank):
        j = next(j for j in range(len(mat)) if reduced[i, j])
        if reduced[i, len(mat)]:
            h[info[j]] = int(reduced[i, len(mat)])
    return h


def rational(ps):
    val = []
    data = []
    for k, n in [(3, 16), (4, 17), (5, 17)]:
        cols, mat, info, sel = relations(ps, n, k)
        for q, x, y in sel[:2 if k == 3 else 1]:
            h = proof(cols, mat, info, q)
            val.append((1, q, h))
            data.append((k, n, x, y))
    verify(ps, val)
    return val, data


def write(name, title, imports, body, meta=()):
    def path(m):
        if m.startswith('Mathlib.'):
            return m
        return 'J2.'+m if '.' in m else 'J2.Twenty375.Angular.'+m
    header = ''.join('public import '+path(m)+'\n' for m in imports.split())
    if meta:
        header += ''.join('meta import '+path(m)+'\n' for m in meta)
        header += 'import J2.Check.GroupedCheck\n'
    text = f"""module

{header}
/-! # {title}

Generated by tools/certificates/generate375_twenty_angle.py. -/

@[expose] public section
namespace J2.Twenty375.Angular
open Check

{body.strip()}

end J2.Twenty375.Angular
"""
    (OUT / f'{name}.lean').write_text(text)


def sequence(name, vals):
    return f'def {name} : ℕ → Check.Sum\n' + ''.join(
        f'  | {i} => {literal(v)}\n' for i, v in enumerate(vals)) + '  | _ => []\n\n'


def tables(d, f, g, u, eqs):
    text = ''.join(sequence(name, row) for name, row in zip(
        ['defectRow', 'small', 'large', 'sqrtRow'], (d, f, g, u)))
    text += ''.join(f'def eq{i} : Check.Sum := {literal(q)}\n\n' for i, q in enumerate(eqs, 10))
    text += 'def system := ['+','.join(f'eq{i}' for i in range(10, 20))+']\n'
    write('Tables', 'Angular coefficient tables over the prime field', 'Rows Check.PolyJet', text)
    text = """theorem table_relations :
    (List.range 14).all (fun i => modZero 53 (relation small large defectRow i)) = true := by
  decide +kernel

theorem table_low :
    (List.range 10).all (fun i => modZero 53 (row 3 (-2) 0 small large i)) = true := by
  decide +kernel

theorem sqrt_check : polyJetTest 53 1 2 7 small sqrtRow = true := by decide +kernel

"""
    write('FirstRows', 'The low Euler equations and the square root', 'Tables', text)
    for idx in range(10, 20, 2):
        part = ''.join(f"""theorem check_eq{i} :
    modZero 53 (add (row 3 (-2) 0 small large {i}) (times (1,-1) eq{i})) = true := by
  decide +kernel

""" for i in range(idx, idx+2))
        write(f'High{idx}', f'Euler coefficients of order {idx} and {idx+1}', 'Tables', part)
    text = """variable {K : Type*} [Field K] [CharP K 53] {F G D U : Polynomial K}

def assignment (D : Polynomial K) : ℕ → K
  | 2 => D.coeff 1
  | 3 => D.coeff 2
  | 5 => D.coeff 3
  | 7 => D.coeff 4
  | 11 => D.coeff 5
  | _ => 0

omit [CharP K 53] in
private theorem eval_defect (h : Profile F G D U) (i : ℕ) :
    eval (assignment D) (defectRow i) = D.coeff i := by
  by_cases hi : i ≤ 5
  · interval_cases i <;>
      simp only [defectRow,eval,value_one,Int.cast_one,one_mul,add_zero,h.unit] <;>
      rw [value_prime _ (by decide)] <;> rfl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ i by omega)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h.degree]; omega)]
  rw [Nat.add_comm]; rfl

private theorem read_table (h : Profile F G D U) (i : ℕ) :
    eval (assignment D) (small i) = F.coeff i ∧ eval (assignment D) (large i) = G.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · simp [hi,small,large,eval,value_one,h.model.left,h.model.right]
    by_cases hl : i ≤ 13
    · refine step h (eval_defect h) (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
        (by omega) hl (List.all_eq_true.mp table_relations _ (List.mem_range.mpr (by omega))) ?_
      split
      next hi' => exact List.all_eq_true.mp table_low _ (List.mem_range.mpr (by omega))
      next hi' => interval_cases i <;> rfl
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 14 ≤ i by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h.left]; omega : F.natDegree < 14+i),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [h.right]; omega : G.natDegree < 14+i),
      Nat.add_comm]
    exact ⟨rfl,rfl⟩

theorem Profile.tables (h : Profile F G D U) :
    let σ := assignment D
    value σ 11 ≠ 0 ∧ eval σ (small 9) = F.coeff 9 ∧ eval σ (large 13) = G.coeff 13 ∧
      eval σ (sqrtRow 6) = U.coeff 6 ∧ Zeroes σ system := by
  intro σ
  have hf (j) := (read_table h j).1
  have hg (j) := (read_table h j).2
  refine ⟨?_,hf 9,hg 13,?_,?_⟩
  · rw [value_prime _ (by decide)]
    change D.coeff 5 ≠ 0
    rw [← h.degree,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by intro e; have := h.degree; simp [e] at this)
  · have ht : Good.Segment 1 2 7 F U := by
      refine ⟨h.model.left,h.root.first,?_⟩
      have ha : Polynomial.X^7 ∣ U^2-F^1 := by rw [pow_one]; exact h.root.square.lower (by decide)
      have he := GD.theta_dvd (f := F) (m := 1) (n := 1) ha
      rw [GD.theta_power _ _ 1 (by decide : 0 < 2),GD.xpow_cancel (by
        rw [Polynomial.eval_pow,← Polynomial.coeff_zero_eq_eval_zero,h.root.first,one_pow]
        exact one_ne_zero)] at he
      exact he
    exact eval_poly_jet ht (by decide) (by decide) (by decide) hf rfl sqrt_check 6 (by decide)
  intro e he
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with """+'|'.join('rfl' for _ in eqs)+'\n'
    for i in range(10, 20):
        text += f'  · exact h.equation hf hg (by decide : {i} < 22) check_eq{i}\n'
    write('Read', 'Reading the defect table in characteristic 53',
          'FirstRows '+' '.join(f'High{i}' for i in range(10, 20, 2)), text)


VARS = 'variable {K : Type*} [Field K] [CharP K 53] {σ : ℕ → K}\n\n'


def database(inputs, steps, scope, source, prevproof, previous, break_after):
    """Each new database places the last proved polynomial at the front."""
    sizes = list(map(len, inputs))
    n = len(sizes)
    body, meta = VARS, set()
    prev = source
    for j, (s, row, h) in enumerate(steps):
        i = j+1
        assert s in [1,11]
        terms = [(j+t if t < n else j+n-1-t, m, c) for (t,m),c in sorted(h.items())]
        cert = chunks(chunks(terms, 7), 7)
        cuts = grouped_cuts(sizes, cert, 10500)
        test = '  decide +kernel'
        if cuts:
            meta.add(previous)
            test = f'  unfold modCancel\n  verify_grouped {prev} {scope}Terms{i} {literal(cuts)}'
        var = 'hx' if s == 11 else '(by rw [value_one]; exact one_ne_zero)'
        body += f"""def {scope}Row{i} : Check.Sum := {literal(row)}

def {scope}Db{i} := {scope}Row{i}::{prev}

def {scope}Terms{i} : Groups := {lean_list(cert)}

theorem {scope}Check{i} :
    modCancel 53 {s} {prev} {scope}Row{i} {scope}Terms{i} = true := by
{test}

theorem {scope}Step{i} (hx : value σ 11 ≠ 0) (h : Zeroes σ system) :
    Zeroes σ {scope}Db{i} :=
  Zeroes.cancel {prevproof} {var} {scope}Check{i}

"""
        sizes.insert(0, len(row))
        prev, prevproof = f'{scope}Db{i}', f'({scope}Step{i} hx h)'
        if i in break_after or i == len(steps):
            name = f'{scope.capitalize()}{i}'
            write(name, f'Angular elimination through step {i}', previous+' Check.Saturate', body, sorted(meta))
            previous = name
            body, meta = VARS, set()
    return previous, prev, prevproof, sizes


def units(eqs, u, reduced, module, db, obtained):
    snippets = [VARS]
    for extra, scope, expr in [({2: 1}, 'origin', 'value σ 2'),
                                (u[6], 'tail', 'eval σ (sqrtRow 6)')]:
        base = [extra]+list(reversed(reduced[-4:]))
        steps = saturation(base, 18)
        assert steps[-1][1] == {1: 1}
        term = '[(2,1)]' if scope == 'origin' else 'sqrtRow 6'
        snippets.append(f'def {scope}Base := {term} :: {db}.take 4\n\n')
        proof_lines = [f'  have h0 : Zeroes σ {scope}Base := ({obtained}.take 4).cons ',
                       '(by simp [eval,he])\n' if scope == 'origin' else 'he\n']
        prev = scope+'Base'
        for j,(s,r,h) in enumerate(steps):
            assert s == 11
            tag = scope+str(j+1)
            ts = [(j+i if i<5 else j+4-i,m,a) for (i,m),a in sorted(h.items())]
            cert = chunks(chunks(ts, 7), 7)
            snippets.append(f"""def {tag}Row : Check.Sum := {literal(r)}
def {tag}Db := {tag}Row::{prev}
def {tag}Terms : Groups := {lean_list(cert)}

theorem {tag}Check : modCancel 53 11 {prev} {tag}Row {tag}Terms = true := by
  decide +kernel

""")
            proof_lines.append(f'  have h{j+1} : Zeroes σ {tag}Db := h{j}.cancel hx {tag}Check\n')
            prev = tag+'Db'
        snippets.append(f"""theorem {scope}_ne (hx : value σ 11 ≠ 0) (h : Zeroes σ system) :
    {expr} ≠ 0 := by
  intro he
{''.join(proof_lines)}  exact Zeroes.impossible h{len(steps)}

""")
    write('Units', 'The first defect coefficient and the sixth amplitude are units',
          module+' Check.Cascade', ''.join(snippets))


def byte(poly):
    assert len(poly) <= 32 and all(int(v) < 256 for v in poly)
    return sum(int(v) << (8*i) for i,v in enumerate(poly))


def squarings(h):
    x = flint.nmod_poly([0, 1], P)
    chain, bit = [], P**13
    r = x
    assert pow(x, bit, h) == r
    while bit > 1:
        w = pow(x, bit//2, h)
        q, rem = divmod(r-w*w*x**(bit%2), h)
        assert not rem
        chain.append((byte(w),byte(q)))
        bit //= 2
        r = w
    assert r == x
    return chain


def balanced(t):
    return flint.fmpz_poly([(int(c)+P//2)%P-P//2 for c in t])


def string(poly):
    summands = []
    for j,c in enumerate(poly):
        if c:
            x = '' if j == 0 else '*x' if j == 1 else f'*x^{j}'
            summands.append(f'{c}{x}')
    return '+'.join(summands).replace('+-','-') or '0'


def frobenius(data):
    ints = [(balanced(a), balanced(b)) for _,_,a,b in data]
    (a,b),(c,d) = ints[:2]
    f = b*c-a*d
    assert int(f.leading_coefficient()) == 1
    h = flint.nmod_poly([int(v) % P for v in f], P)
    cs = squarings(h)
    coeff = [int(v) for v in f][:-1]
    body = """scoped instance prime53 : Fact (Nat.Prime 53) := ⟨by decide⟩

variable {K : Type*} [Field K] [CharP K 53] {x y : K}

"""
    for i,(a,b) in enumerate(ints, 1):
        body += f'def low{i} (x : K) : K := {string(a)}\n'
        body += f'def high{i} (x : K) : K := {string(b)}\n\n'
    body += f"""def modulus : List ℤ := {literal(coeff)}

omit [CharP K 53] in
theorem determinant (h₁ : low1 x + y*high1 x = 0) (h₂ : low2 x + y*high2 x = 0) :
    Packed.monicVal x modulus = 0 := by
  simp only [modulus,Packed.monicVal,low1,low2,high1,high2] at *
  push_cast
  linear_combination ({string(ints[0][1])}) * h₂ - ({string(ints[1][1])}) * h₁

def chain : Packed.HalfPowers := {lean_list(cs)}

theorem powers_check :
    Packed.powers 53 (Packed.monicWord 53 modulus) (53^13) Packed.indet chain = true := by
  decide +kernel

theorem fixed_coordinate (hx : Packed.monicVal x modulus = 0) :
    iterateFrobenius K 53 13 x = x := by
  have he := Packed.monic_ok (by decide : 0 < 53) x modulus
  rw [hx] at he
  change x^(53^13) = x
  exact (Packed.powers_ok (by decide) he (Packed.variable_word x) powers_check).symm

"""
    for i in [1,3,4]:
        a,b = ints[i-1]
        g = flint.nmod_poly([int(v) % P for v in b], P)
        gcd, s, t = g.xgcd(h)
        assert gcd == 1
        s,t = balanced(s),balanced(t)
        w = (s*b+t*f-1)//P
        assert s*b+t*f-1 == P*w
        body += f"""theorem high{i}_ne (hx : Packed.monicVal x modulus = 0) : high{i} x ≠ 0 := by
  intro he
  simp only [modulus,Packed.monicVal,high{i}] at hx he
  push_cast at hx
  have hp : (53:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 53
  apply one_ne_zero (α := K)
  linear_combination ({string(s)})*he+({string(t)})*hx-({string(w)})*hp

theorem fixed{i} (hx : Packed.monicVal x modulus = 0)
    (h : low{i} x+y*high{i} x = 0) : iterateFrobenius K 53 13 y = y := by
  have e := congrArg (iterateFrobenius K 53 13) h
  have hv : iterateFrobenius K 53 13 (low{i} x) = low{i} x := by
    simp [low{i},fixed_coordinate hx,map_ofNat]
  have hw : iterateFrobenius K 53 13 (high{i} x) = high{i} x := by
    simp [high{i},fixed_coordinate hx,map_ofNat]
  rw [map_add,map_mul,hv,hw,map_zero] at e
  exact mul_right_cancel₀ (high{i}_ne hx) (add_left_cancel (e.trans h.symm))

"""
    write('Frobenius','The normalized angular coordinates are fixed by the thirteenth Frobenius',
          'Check.PackedFrobenius Mathlib.Algebra.CharP.Lemmas', body)


def normalized(data, targets, module, db, proc):
    text = VARS + """def primes : List ℕ := [2,3,5,7,11]

def weight : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 5 => 3
  | 7 => 4
  | 11 => 5
  | _ => 0

def norm (σ : ℕ → K) (i : ℕ) := value σ i*(value σ 2)⁻¹^weight i

omit [CharP K 53] in
theorem normal (σ : ℕ → K) {i : ℕ} (hi : i ∈ primes) :
    value (norm σ) i = value σ i*(value σ 2)⁻¹^weight i := by
  have he : primes.all (fun i => decide (Nat.Prime i)) = true := by decide +kernel
  rw [value_prime _ (of_decide_eq_true (List.all_eq_true.mp he i hi))]
  rfl

omit [CharP K 53] in
theorem one (h : value σ 2 ≠ 0) : value (norm σ) 2 = 1 := by
  rw [normal _ (by decide : 2 ∈ primes),weight,pow_one,mul_inv_cancel₀ h]

"""
    for i, ((k,n,a,b),(_,q,_)) in enumerate(zip(data,targets),1):
        x = LABELS[k-1]
        def term(m):
            u,v,r,s,t = factors(m,5)
            assert r+s+t in [0,1]
            return f'(2^{u}*3^{v}*{x if r+s+t else 1},{(q[m]+P//2)%P-P//2})'
        lit = '[' + ','.join(term(m) for m in sorted(q)) + ']'
        text += f"""theorem reduced{i} (hx : value σ 11 ≠ 0) (h : Zeroes σ system) :
    low{i} (value (norm σ) 3)+value (norm σ) {x}*high{i} (value (norm σ) 3) = 0 := by
  have hv : eval σ linkRow{i} = 0 := {proc} _ (by
    simp only [linkDb4,linkDb3,linkDb2,linkDb1,List.mem_cons]
    tauto)
  have hh := sameWeight_eval (d := (value σ 2)⁻¹) (l := primes) (w := weight)
    (k := 17) (fun _ => normal σ) (by decide +kernel) hv
  have ht : modZero 53 (add linkRow{i} (times (1,-1) {lit})) = true := by decide +kernel
  have hs := eval_modZero (σ := norm σ) ht
  rw [eval_add,eval_times,value_one,hh] at hs
  simp only [eval,value_mul,value_pow,value_one,one (origin_ne hx h)] at hs
  unfold low{i} high{i}
  push_cast at hs
  linear_combination -hs

"""
    text += """theorem normal_fixed (hx : value σ 11 ≠ 0) (h : Zeroes σ system)
    (i : ℕ) (hi : i ∈ primes) :
    iterateFrobenius K 53 13 (value (norm σ) i) = value (norm σ) i := by
  have ht := determinant (reduced1 hx h) (reduced2 hx h)
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · rw [one (origin_ne hx h),map_one]
  · exact fixed_coordinate ht
  · exact fixed1 ht (reduced1 hx h)
  · exact fixed3 ht (reduced3 hx h)
  · exact fixed4 ht (reduced4 hx h)
"""
    write('Normalized', 'Normalizing the weight-one coordinate', module+' Units Frobenius Check.Target Check.Projective', text)


def main():
    OUT.mkdir(exist_ok=True)
    d,f,g,u,eqs = euler()
    tables(d,f,g,u,eqs)
    steps = saturation(eqs, 21)
    assert len(steps) == 29
    first,db,call,_ = database(eqs,steps,'cut','system','h','Tables',[3,6,10,14,19,24])
    reduced = [r for _,r,_ in steps]
    units(eqs,u,reduced,first,db,call)
    targets,data = rational(reduced)
    frobenius(data)
    # The Lean database prepends each new row.
    aligned = [(s,r,{(len(reduced)-1-j,m):c for (j,m),c in q.items()}) for s,r,q in targets]
    full = [*reversed(reduced),*eqs]
    verify(full,aligned)
    last,end,proc,_ = database(full,aligned,'link',db,call,first,[])
    normalized(data,targets,last,end,proc)


if __name__ == '__main__':
    main()
