"""Generate kernel-checked certificates for the direct triple family.

After the leading parameter is specialized, the triangular part of the
system is solved modulo p. In the remaining equations all slots have
positive weight. For each slot we exhibit an ideal membership for a
pure power, then set the slot to zero before processing the next one.

Run with python-flint. For k >= 7 the large systems also need a C++17
compiler and OpenBLAS. Set OPENBLAS_NUM_THREADS to control parallelism.
The Lean build only needs the generated Lean files.
"""
import argparse
from functools import cache
from io import StringIO
from math import prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import flint

from direct import Chart, slot
from linear import combine, lean_list, literal, product
from macaulay import monomials
from modular import clean, echelon


def steps(k):
    """Row keys and new pivots in the four equations of §3.5."""
    r, s = 2*k+1, 3*k+1
    yield [(1, j) for j in range(2, k+2)], [slot(2, j) for j in range(2, k+2)]
    for w in range(r+1):
        keys = [(3, s-w)]
        targets = [slot(3, r-w), slot(4, s-w)]
        if w < r:
            keys.append((2, r-w))
            if w:
                targets.append(slot(1, r-w))
        if w:
            keys.append((4, 4*k+1-w))
        yield keys, targets
    yield [(3, j) for j in range(1, k)], [slot(4, j) for j in range(1, k)]
    yield [(4, j) for j in range(1, 2*k)], []


def run(k, p, g):
    c = Chart(k)
    db = {c.G: {1: g}}
    out = []
    for keys, vs in steps(k):
        rows = []
        for key in keys:
            f = {}
            for x, y, a in c.rows[key]:
                combine(f, a, product(db.get(x, {x: 1}), db.get(y, {y: 1})))
            rows.append(clean(f, p))
        sol, tail, free = echelon(rows, vs, p)
        assert not free
        for x, (f, _) in sol.items():
            db[x] = f
        out.append((keys, sol, tail))
    return c, db, out, list(zip(range(4*k, 2*k+1, -1), rows))


@cache
def powers(wt, n):
    return [prod(v**a for (v, _), a in zip(wt, es))
            for es in monomials(n, tuple(w for _, w in wt))]


def matrix(w, qs, n, p):
    wt = tuple(w.items())
    idx = {a: i for i, a in enumerate(powers(wt, n))}
    sources = [(i, t) for i, (d, _) in enumerate(qs) for t in powers(wt, n-d)]
    a = flint.nmod_mat(len(sources), len(idx), p)
    for j, (i, t) in enumerate(sources):
        for m, b in qs[i][1].items():
            a[j, idx[t*m]] = b
    return a, sources, idx


def certify(w, qs, n, p, x):
    """Find multipliers of the given weight and verify the sparse sum."""
    a, sources, idx = matrix(w, qs, n, p)
    print("basis", a.nrows(), a.ncols(), "at", n, flush=True)
    reduced, rank = a.transpose().rref()
    pivots = []
    start = 0
    for i in range(rank):
        while not reduced[i, start]:
            start += 1
        pivots.append(start)
        start += 1
    del a, reduced
    target = x**(n//w[x])
    # Use the transpose to choose independent rows. The last column
    # is the required pure power, with the opposite sign.
    b = flint.nmod_mat(len(idx), rank+1, p)
    for col, j in enumerate(pivots):
        i, m = sources[j]
        for a, v in qs[i][1].items():
            b[idx[a*m], col] = v
    b[idx[target], rank] = p-1
    sol, r = b.rref()
    assert r == rank
    res = [{} for _ in qs]
    for j, index in enumerate(pivots):
        v = int(sol[j, rank])
        i, m = sources[index]
        if v:
            res[i][m] = v
    check = {target: 1}
    for (_, q), h in zip(qs, res):
        combine(check, 1, product(q, h))
    assert not clean(check, p)
    return res


def large(w, qs, n, p, x, solver):
    """Encode exponents in six bits per label. Since the weighted degree
    is at most 62, addition of keys is carry free for every product."""
    assert n < 64 and len(w) <= 10
    wt = tuple(w.items())
    target = x**(n//w[x])

    def key(t):
        code = 0
        for i, v in enumerate(w):
            while t % v == 0:
                t //= v
                code += 1 << (6*i)
        assert t == 1
        return code

    idx = {a: i for i, a in enumerate(powers(wt, n))}
    sources = [(i, t, key(t)) for i, (d, _) in enumerate(qs) for t in powers(wt, n-d)]
    # Eliminate the largest powers of the first variable first to keep
    # the number of rows touched by each panel small.
    sources.sort(key=lambda a: -(a[2] % 64))
    f = StringIO()
    print(p, len(idx), len(sources), len(qs), idx[target], file=f)
    for z in idx:
        print(key(z), file=f)
    for _, q in qs:
        print(len(q), file=f)
        for m, b in q.items():
            print(key(m), b, file=f)
    for i, _, s in sources:
        print(i, s, file=f)
    print("matrix", p, len(idx), len(sources), len(qs), idx[target], flush=True)
    ans = subprocess.run([solver], input=f.getvalue(), stdout=subprocess.PIPE,
                         text=True, check=True)
    res = [{} for _ in qs]
    for (i, m, _), v in zip(sources, map(int, ans.stdout.split()), strict=True):
        if v:
            res[i][m] = v
    # Recheck using the original prime-product encoding of monomials.
    check = {target: 1}
    for (_, q), h in zip(qs, res):
        for z, v in h.items():
            for m, b in q.items():
                r = z*m
                check[r] = check.get(r, 0) + v*b
    assert not clean(check, p)
    return res


def sequence(k, p, g, plan, solver=None):
    c, _, _, qs = run(k, p, g)
    w = dict(c.free)
    certs = []
    for weight, n in plan:
        x = next(x for x in w if w[x] == weight)
        assert n % weight == 0
        if solver and n >= 39:
            cs = large(w, qs, n, p, x, solver)
        else:
            cs = certify(w, qs, n, p, x)
        certs.append((x, n//weight, cs))
        del w[x]
        qs = [(d, {m: a for m, a in f.items() if m % x}) for d, f in qs]
    assert not w
    return certs


OUT = Path(__file__).resolve().parents[2] / "J2/WideTriple"
NAMES = {6: 'Six', 7: 'Seven', 8: 'Eight'}
NONRESIDUE = {6: 11, 7: 7, 8: 5}


def output(k, part, imports, title, body, prime=None):
    label = NAMES[k]
    imp = "\n".join("public import J2."+mod for mod in imports.split())
    extra = "" if prime is None else f" [CharP K {prime}]"
    text = f"""module

{imp}

/-! # {title}

Generated by tools/certificates/generate_wide_triple.py.
The kernel verifies the equations and the polynomial identities. -/

@[expose] public section
namespace J2.WideTriple.{label}
open Check Direct IsLocalRing

set_option maxRecDepth {64000 if k >= 7 and part in ("Power", "End") else 16384}
set_option maxHeartbeats 10000000
variable {{K : Type*}} [Field K]{extra} {{σ : ℕ → K}}

{body.strip()}

end J2.WideTriple.{label}
"""
    (OUT / (label + part + ".lean")).write_text(text)


def input_table(k, p, g):
    c = Chart(k)
    r, s = 2*k+1, 3*k+1
    coords = []
    for i, n in enumerate([k+1, r, k+1, r, s]):
        for j in range(n):
            if (i in (0, 2) and j == 1) or (i in (1, 2, 4) and j == 0):
                continue
            coords.append((slot(i, j), n-j))
    keys = [key for source, _ in steps(k) for key in source]
    text = f"""
theorem family : Family {k} {r} {s} := by constructor <;> decide +kernel

def data : Table where
  coords := {literal(coords)}
  rows := {literal(keys)}

abbrev equations := data.equations {k}

theorem valid : data.valid {k} = true := by decide +kernel

theorem head (h : Solution σ (Direct.test {k})) : Leading {k} σ := by
  unfold Leading
  rw [show label (32+(2*{k}+1)) = {c.G} by decide,
    show label (64+({k}+1)) = {slot(2,k+1)} by decide,
    show label (96+(2*{k}+1)) = {slot(3,r)} by decide,
    show label (128+(3*{k}+1)) = {slot(4,s)} by decide]
  constructor
"""
    for key in [(0, 0), (1, k+1), (2, r), (3, s)]:
        i, j = key
        text += f"""  · have ht := h {i} {j}
    rw [show Direct.test {k} {i} {j} = {literal(c.rows[key])} by decide +kernel] at ht
    norm_num [rowValue,value_one] at ht ⊢
    linear_combination ht
"""
    a = (6*r*g-3*(k+1))%p
    q = NONRESIDUE[k]
    text += f"""
theorem reduced [CharZero K] [IsAlgClosed K]
    (h : Solution σ (Direct.test {k})) (hn : value σ (label 96) ≠ 0) :
    ∃ (A : ValuationSubring K) (_ : CharP (ResidueField A) {p}) (ρ : ℕ → ResidueField A),
      Solution ρ equations ∧ value ρ {c.G} = {g} ∧ ∃ i ∈ data.slots, value ρ i ≠ 0 := by
  have hh := head h
  obtain ⟨A,hA,hg⟩ := Head.place (p := {p}) (a := {a}) (r := {g}) hh (by decide)
    (by decide) (irreducible (q := {q}) (m := {q//2}) (by decide) rfl (by decide)
      (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  obtain ⟨ρ,hs,hr,hv⟩ := Table.reduce h hn hh hg (by decide) (by decide) (by decide) valid
  rw [show label (32+(2*{k}+1)) = {c.G} by decide] at hr
  exact ⟨A,hA,ρ,hs,by simpa using hr,hv⟩
"""
    output(k, "Input", "WideTriple.Input", f"The leading roots and the reduction at {p} for ({r},{s})", text)

def high(k, p, g):
    c, _, st, qs = run(k, p, g)
    n = NAMES[k]
    body = f"""
def db0 : Book := [({c.G},1,[(1,{g})])]

omit [CharP K {p}] in
theorem root (hg : value σ {c.G} = {g}) : Holds σ db0 := by
  apply (Check.start σ).cons
  apply solved_iff.mpr
  simp [Check.eval,value_one,hg]
"""
    call= "(root hg)"
    for i, (keys, sol, tail) in enumerate(st):
        rows = [(a, b, 1) for a, b in keys]
        if sol:
            fresh = [(x, 1, q) for x, (q, _) in sol.items()]
            certs = [[(j, 1, a) for j, a in sorted(m.items())] for _, m in sol.values()]
            assert not tail
        else:
            assert i == len(st)-1
            body += f"""
theorem known (h : Solution σ equations) (hg : value σ {c.G} = {g}) : Holds σ db{i} :=
  {call}
"""
            output(k, "High", f"WideTriple.{n}Input Check.Rewrite", "Solving the leading rows in descending order", body, p)
            imports = f"WideTriple.{n}High Check.ProjectiveScale"
            if k == 6:
                body = f"""
def conditions : List Check.Sum := {lean_list([q for _,q in qs])}

def limits : Book := conditions.map fun f => (0,1,f)

def lastRows : Lines := {literal(rows)}

def lastProof : List Combo := {literal([[(j,1,1)] for j in range(len(qs))])}

theorem low : modStage {p} equations db{i} lastRows limits lastProof = true := by
  decide +kernel

theorem residuals (h : Solution σ equations) (hg : value σ {c.G} = {g}) :
    Zeroes σ conditions := by
  have ht := h.modStage (known h hg) low
  intro f hf
  exact ht (0,1,f) (List.mem_map_of_mem hf)
"""
            else:
                imports += " Check.LaneRows"
                x,y = list(c.free)[:2]
                names = []
                body = ""
                proofs = ""
                for j,((a,b),(_,q)) in enumerate(zip(keys, qs), 1):
                    names.append(f"eq{j}")
                    body += f"""
def eq{j} : Check.Sum := {literal(q)}

theorem low{j} : Lanes.residual {p} {x} {y} db{i} (equations {a} {b}) eq{j} = true := by
  decide +kernel
"""
                    proofs += f"  refine Zeroes.cons ?_ (Lanes.residual_zero h hd (by decide) (by decide) low{j})\n"
                body += f"""
def conditions : List Check.Sum := [{','.join(names)}]

theorem residuals (h : Solution σ equations) (hg : value σ {c.G} = {g}) :
    Zeroes σ conditions := by
  have hd := known h hg
{proofs}  exact Check.empty σ
"""
            body += f"""
def free : List ℕ := {literal(list(c.free))}

def degrees (x : ℕ) : ℕ := ({literal(list(c.free.items()))} : List (ℕ × ℕ)).lookup x |>.getD 0

theorem homogeneous : graded free degrees {4*k+1} conditions = true := by decide +kernel

theorem eliminated : (data.slots.all (clears db{i} free)) = true := by decide +kernel

theorem empty (h : Solution σ equations) (hg : value σ {c.G} = {g})
    (hz : ∀ x ∈ free, value σ x = 0) : ∀ x ∈ data.slots, value σ x = 0 :=
  fun x hx => (known h hg).clears hz (List.all_eq_true.mp eliminated x hx)
"""
            output(k, "Low", imports, "The remaining homogeneous equations and the source", body, p)
            return
        j = i+1
        body += f"""
def rows{j} : Lines := {literal(rows)}
def fresh{j} : Book := {lean_list(fresh)}
def certs{j} : List Combo := {literal(certs)}
def db{j} := fresh{j} ++ db{i}

theorem step{j} : modStage {p} equations db{i} rows{j} fresh{j} certs{j} = true := by decide +kernel

theorem use{j} (h : Solution σ equations) (hd : Holds σ db{i}) : Holds σ db{j} :=
  (h.modStage hd step{j}).append hd
"""
        call = f"(use{j} h {call})"

def codes(f, x, y, z=None):
    data = {}
    for m, a in f.items():
        if z:
            while m % z == 0:
                m //= z
        i = j = 0
        while m % x == 0:
            m //= x
            i += 1
        while m % y == 0:
            m //= y
            j += 1
        assert i < 40 and j < 50
        seq = data.setdefault(m, [])
        seq.extend([0]*(j+1-len(seq)))
        seq[j] += a*256**i
    return sorted(data.items())


def elimination(k, p, g, certs):
    label = NAMES[k]
    free = Chart(k).free
    name = f"WideTriple.{label}"
    for i, (z, power, cs) in enumerate(certs):
        if i == 0:
            x, y = list(free)[1:3]
            form = f"bezout {p} (pack {p} {x} {y} (conditions.map (atOne {z} {4*k+1})))"
            term = f"h.off_chart (by decide) (by decide) homogeneous (by decide) (by decide) check0"
            source= "conditions"
            body= ""
        else:
            x, y = (list(free)+[2])[:2]
            source = f"after{i}"
            form = f"bytePower {p} {x} {y} {source} {z} {power}"
            term = f"byte_zero h (by decide) (by decide) check{i}"
        payload = [codes(u, x, y, z if i == 0 else None) for u in cs]
        body += f"""
def proof{i} : List Codes := {lean_list(payload)}

theorem check{i} : {form} proof{i} = true := by
  decide +kernel

theorem kill{i} (h : Zeroes σ {source}) : value σ {z} = 0 :=
  {term}
"""
        if i+1 < len(certs):
            body += f"""
def after{i+1} := {source}.map (remove {z})

theorem drop{i+1} (h : Zeroes σ {source}) : Zeroes σ after{i+1} :=
  h.erase (kill{i} h)
"""
        if i == 0:
            output(k, "Power", name+"Low Check.UnitChart",
                   "The chart of weight one has no solution", "open Lanes\n"+body, p)
            body= "open Lanes\n"
        del free[z]
    call= "h"
    body+="""
theorem all_zero (h : Zeroes σ conditions) : ∀ x ∈ free, value σ x = 0 := by
  intro x hx
  simp only [free,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with """+"|".join(["rfl"]*len(certs))+"\n"
    order = list(Chart(k).free)
    for x in order:
        i = next(i for i, (z, _, _) in enumerate(certs) if z == x)
        call= "h"
        for j in range(i):
            call = f"(drop{j+1} {call})"
        body += f"  · exact kill{i} {call}\n"
    r, s = 2*k+1, 3*k+1
    body += f"""
theorem contradiction (h : Solution σ equations) (hg : value σ {slot(1,r)} = {g}) :
    ∀ i ∈ data.slots, value σ i = 0 :=
  empty h hg (all_zero (residuals h hg))

omit [CharP K {p}] in
theorem impossible [CharZero K] [IsAlgClosed K] : Impossible K {k} := by
  intro σ h hn _
  obtain ⟨A,hA,ρ,hρ,hr,i,hi,hv⟩ := reduced h hn
  exact hv (contradiction hρ hr i hi)

omit [CharP K {p}] in
theorem exclude [CharZero K] [IsAlgClosed K] {{P Q H : Plane K}} {{u : K}}
    (h : Branch P Q H u 16 {r} {s} 12 4 4 1 4 3 3) : False :=
  Direct.exclude family (by decide) impossible h
"""
    output(k, "End", name+"Power", "All remaining positive weights vanish", body, p)

def generate(k, p, g, plan, solver=None):
    input_table(k, p, g)
    high(k, p, g)
    elimination(k, p, g, sequence(k, p, g, plan, solver))


PLANS = {
    6: (37, 27, [(1, 40), (2, 32), (4, 24), (5, 20), (7, 14), (3, 15)]),
    7: (43, 31, [(1, 50), (2, 42), (3, 33), (5, 25), (4, 28), (8, 16), (6, 18)]),
}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="?", type=int, choices=PLANS, default=6)
    parser.add_argument("--solver", type=Path, help="use a prebuilt panel executable")
    args = parser.parse_args()
    if args.k == 6:
        generate(6, *PLANS[6])
    elif args.solver:
        generate(args.k, *PLANS[args.k], args.solver.resolve())
    else:
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / "panel"
            source = Path(__file__).with_name("panel.cpp")
            subprocess.run(["c++", "-std=c++17", "-O3", "-march=native",
                            source, "-lopenblas", "-o", binary], check=True)
            generate(args.k, *PLANS[args.k], binary)
