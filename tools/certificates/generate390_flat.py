"""Construct the zero-velocity comparison tables and left inverses.

Run from the repo root with Python 3. No third-party packages are needed.
Lean recomputes every selected entry from SingleFlat, then checks the inverses.
"""

from dataclasses import dataclass, field
from itertools import zip_longest
from pathlib import Path

ROOT = Path("J2/ThreeNinetyOne/Eleven")
WIDTH = 53
DEG = 49


def axis(i, width=WIDTH):
    return tuple(int(i == j) for j in range(width))


@dataclass(frozen=True)
class Expansion:
    # Keys are monomial labels, using primes 2, 3 and 5.
    ref: dict = field(default_factory=dict)
    error: tuple = (0,) * WIDTH

    def __add__(self, other):
        r = self.ref.copy()
        for i, a in other.ref.items():
            r[i] = r.get(i, 0)+a
        return Expansion(r, tuple((x+y) % 7 for x, y in
                                  zip_longest(self.error, other.error, fillvalue=0)))

    def __sub__(self, other):
        return self + other * (-1)

    def __mul__(self, other):
        if isinstance(other, int):
            other = Expansion({1: other})
        a, b = self.ref.get(1, 0), other.ref.get(1, 0)
        r = {}
        for i, v in self.ref.items():
            for j, w in other.ref.items():
                r[i*j] = r.get(i*j, 0)+v*w
        return Expansion(r, tuple((a*y+b*x) % 7 for x, y in
                                  zip_longest(self.error, other.error, fillvalue=0)))

    __rmul__ = __mul__

    def row(self, generators):
        v = list(self.error)
        for i, a in self.ref.items():
            if i == 1:
                assert a % 7 == 0
                v[0] = (v[0]+a//7) % 7
            elif i in generators:
                j = generators.index(i)+1
                v[j] = (v[j]+a) % 7
            elif not any(i % j == 0 for j in generators):
                assert a % 7 == 0, (i, a)
        return v


ZERO = Expansion()


def times(a, b, n=DEG):
    return [sum((a[j]*b[i-j] for j in range(i+1)), ZERO) for i in range(n)]


def at(a, j):
    return a[j] if 0 <= j < len(a) else ZERO


def reference(plain):
    d = 1 if plain else 3
    r = [{} for _ in range(DEG)]
    for i, a in enumerate([1, 2*d, d*d % 7]):
        for j, b in enumerate((1, 1, 2)):
            r[i*7+j][b] = a
            if i:
                r[i*7+j][3*b] = d if i == 2 else 1
            if i == 2:
                r[i*7+j][9*b] = 2
    if plain:
        for i, a in zip([3, 8, 9, 10, 15, 16, 17], [3, 3, 5, 1, 3, 5, 5]):
            r[i][4] = a
        for i, a in zip([4, 8, 9, 10, 15, 16, 17, 18], [1, 1, 6, 4, 1, 6, 4, 6]):
            r[i][8] = a
    h = [Expansion(p, ZERO.error if i < 2 else axis(i+3)) for i, p in enumerate(r)]
    return h, Expansion({5: 1}), Expansion({1: 1}), Expansion({}, axis(52))


def rows(h, u, v, z):
    h2 = times(h, h)
    h4 = times(h2, h2)
    h5 = times(h4, h)
    h6 = times(h4, h2)
    h7 = times(h6, h)
    far = times(h6, [i*a for i, a in enumerate(h)])

    def drift(h, u, k=0):
        return [u*(8*i-48+5*k)*h[i] + v*(8*i-56+4*k)*at(h, i-1) for i in range(12)]

    dd = drift(drift(h, u, 1), u)
    second = [2*z*(i-7)*at(h, i-2)-dd[i] for i in range(12)]
    third = [6*(a-5*u*dd[i]-4*v*at(dd, i-1)-12*u*z*at(h, i-2)
                -24*v*z*(i-8)*at(h, i-3)) for i, a in enumerate(drift(dd, u))]

    def strip(a, m, n, width):
        for j in range(width):
            a = [(n+j)*a[i] - a[j]*(n+j-m*(i-j))*at(h, i-j) for i in range(12)]
        return a[width:]

    a = strip(second, 7, 37, 2)
    b = strip(third, 6, 31, 3)
    y = [sum((h[j]*(far[37+i-j] - j*h7[37+i-j]) for j in range(i-1)), ZERO)
         for i in range(2, 12)]
    r = [sum(((31+i-7*j)*h[j]*h6[31+i-j] for j in range(i-2)), ZERO)
         for i in range(3, 12)]

    power = Expansion({1: 1})
    scaled = []
    for i in range(12):
        scaled.append(h[i]*power)
        power = power*u
    d = drift(scaled, 1, 1)
    w = []
    for i in range(6):
        w.append(ZERO-d[i]-sum((scaled[i-j]*w[j] for j in range(i)), ZERO))
    f = times(w, w, 6)
    f[2] = f[2]-z
    mean = times(times(w, times(times(f, f, 6), f, 6), 6),
                 [(1-i)*a for i, a in enumerate(f)], 6)[5]
    return (h4[23:]+h5[28:]+[mean]
            + [y[1]*a[i]-a[1]*y[i] for i in range(10) if i != 1]
            + [r[0]*b[i]-b[0]*r[i] for i in range(1, 9)])


def equations(plain):
    gens = [125, 20, 12, 16] if plain else [125, 4]
    mat = [a.row(gens) for a in rows(*reference(plain))]
    mat += [list(axis(j)) for j in ([5, 10] if plain else [5, 10, 3, 4])]
    return mat


def inverse(mat):
    width = len(mat[0])
    work = [list(row)+[int(i == j) for j in range(len(mat))]
            for i, row in enumerate(mat)]
    pivots = list(range(len(mat)))
    for j in range(width):
        k = next(i for i in range(j, len(mat)) if work[i][j])
        pivots[k], pivots[j] = pivots[j], pivots[k]
        work[k], work[j] = work[j], work[k]
        t = pow(work[j][j], -1, 7)
        work[j] = [x*t % 7 for x in work[j]]
        for i, row in enumerate(work):
            if i != j and row[j]:
                work[i] = [(x-y*row[j]) % 7 for x, y in zip(row, work[j])]
    sel = sorted(pivots[:width])
    inv = [[row[width+j] for j in sel] for row in work[:width]]
    return sel, [mat[j] for j in sel], inv


def pack(row):
    return sum(x << (4*j) for j, x in enumerate(row))


def blocks(ends):
    width = ends[-1]
    out = []
    proof = []
    lo = 0
    for hi in ends:
        pos = "i" if not lo else f"(i.val+{lo})"
        out.append(f"""set_option maxHeartbeats 5000000 in
theorem upto_{hi} : ∀ i : Fin {hi-lo}, aligned {pos} := by
  decide +kernel
""")
        if hi != width:
            proof.append(f"  by_cases h{hi} : i.val < {hi}")
        if not lo:
            proof.append(f"  · exact upto_{hi} ⟨_,h{hi}⟩")
        else:
            prefix = "  · " if hi != width else "  "
            proof.append(f"{prefix}simpa only [Nat.sub_add_cancel (by omega : {lo} ≤ i.val)] using")
            proof.append(f"      upto_{hi} ⟨i.val-{lo},by omega⟩")
        lo = hi
    out.append(f"theorem entries (i : Fin {width}) : aligned i := by\n"+"\n".join(proof))
    return "\n".join(out)


def emit(plain, sel, mat, inv):
    def items(name, data):
        body = ",\n    ".join(map(str, data))
        return f"def {name} (i : ℕ) : ℕ :=\n  let data := [\n    {body}]\n  data[i]?.getD 0"

    name = "Plain" if plain else "Pair"
    tag = str(plain).lower()
    bound = 67 if plain else 69
    lean = f"""module

public import J2.ThreeNinetyOne.Eleven.SingleFlat

/-! # Left inverse for the {"single" if plain else "double"} root shape at zero first velocity

Generated by tools/certificates/generate390_flat.py.
Each selected row and each entry of the product are checked by the kernel.
-/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Single.Flat.{name}
open IsLocalRing Check.LinearMod

{items("selected", sel)}

{items("original", map(pack, mat))}

{items("inverse", map(pack, inv))}

theorem indices : ∀ i : Fin 53, selected i < {bound} := by decide +kernel

def aligned (i : ℕ) : Prop :=
  (table {tag} (selected i)).checked (generators {tag}) ∧
    ∀ j : Fin 53, (matrix (generators {tag}) (table {tag} ∘ selected) i j-packed original i j) % 7 = 0

instance (i : ℕ) : Decidable (aligned i) := by unfold aligned; infer_instance

{blocks([17, 37, 41, 44, 48, 53] if plain else [18, 38, 44, 53])}

def isEntry (i j : ℕ) :=
  (product 53 (packed inverse) (packed original) i j-identity i j) % 7 = 0

instance (i j : ℕ) : Decidable (isEntry i j) := by unfold isEntry; infer_instance

set_option maxHeartbeats 3000000 in
theorem first : ∀ i : Fin 20, ∀ j : Fin 53, isEntry i j := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem middle : ∀ i : Fin 20, ∀ j : Fin 53, isEntry (i.val+20) j := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem last : ∀ i : Fin 13, ∀ j : Fin 53, isEntry (i.val+40) j := by decide +kernel

theorem left_inverse : ∀ i j : Fin 53,
    (product 53 (packed inverse) (packed original) i j-identity i j) % 7 = 0 := by
  intro i j
  change isEntry i j
  by_cases h : i.val < 20
  · exact first ⟨_,h⟩ j
  by_cases k : i.val < 40
  · simpa only [Nat.sub_add_cancel (by omega : 20 ≤ i.val)] using
      middle ⟨i.val-20,by omega⟩ j
  simpa only [Nat.sub_add_cancel (by omega : 40 ≤ i.val)] using
    last ⟨i.val-40,by omega⟩ j

theorem trivial_kernel {{K : Type*}} [Field K] {{O : ValuationSubring K}}
    [CharP (ResidueField O) 7] {{σ : ℕ → K}} {{d : K}} {{x : ℕ → ResidueField O}}
    {{fr : Scale O σ d 53 x (generators {tag})}} (h : ∀ i < {bound}, Follows fr (table {tag} i) 0) :
    ∀ i < 53, x i = 0 := by
  refine checked_kernel (fr:=fr) (table {tag} ∘ selected) ?_ ?_ inverse original\n    (fun i => (entries i).2) left_inverse
  · exact fun i hi => h _ (indices ⟨i,hi⟩)
  · exact fun i => (entries i).1

end J2.ThreeNinetyOne.Eleven.Single.Flat.{name}
"""
    (ROOT / f"SingleFlat{name}.lean").write_text(lean, encoding="utf-8")


def main():
    for plain in (True, False):
        sel, mat, inv = inverse(equations(plain))
        print('plain' if plain else 'pair', len(sel), "pivots")
        assert all(sum(a*b for a, b in zip(row, col)) % 7 == int(i == j)
                   for i, row in enumerate(inv) for j, col in enumerate(zip(*mat)))
        emit(plain, sel, mat, inv)


if __name__ == "__main__":
    main()
