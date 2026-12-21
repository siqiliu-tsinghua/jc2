module

public import J2.ThreeNinetyOne.Eleven.TangentPack

/-! # The comparison scale for two infinitesimal parameters -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Packed

/-- Low part of a two-parameter expansion, together with its linear error. -/
structure Layer where
  c : ℤ
  s : ℤ
  t : ℤ
  w : ℤ
  lin : Word

def Layer.ref (a : Layer) (p q : K) :=
  (a.c:K)+a.s*p+a.t*q+a.w*q^2

def Layer.num (k : ℕ) : Layer := ⟨k,0,0,0,lit 0⟩

def Layer.add (a b : Layer) : Layer :=
  ⟨a.c+b.c,a.s+b.s,a.t+b.t,a.w+b.w,Check.Packed.plus a.lin b.lin⟩

def Layer.neg (a : Layer) : Layer := ⟨-a.c,-a.s,-a.t,-a.w,scaleWord (-1) a.lin⟩

def Layer.prod (a b : Layer) : Layer :=
  let sum := Check.Packed.plus
  ⟨a.c*b.c, a.c*b.s+a.s*b.c, a.c*b.t+a.t*b.c, a.c*b.w+a.w*b.c+a.t*b.t,
    sum (sum (scaleWord a.c b.lin) (scaleWord b.c a.lin))
      (sum (scaleWord (a.s*b.s) (axis 1))
        (sum (scaleWord (a.s*b.t+a.t*b.s) (axis 2))
          (scaleWord (a.w*b.t+a.t*b.w) (axis 3))))⟩

instance : Add Layer := ⟨Layer.add⟩
instance : Sub Layer := ⟨fun a b => a.add b.neg⟩
instance : Mul Layer := ⟨Layer.prod⟩
instance : NatCast Layer := ⟨Layer.num⟩

/-- The comparison scale is common to 7, S², ST, T³ and the unknown errors. -/
structure Frame (O : ValuationSubring K) (p q d : K) (n : ℕ)
    (x : ℕ → ResidueField O) : Prop where
  enough : 4 ≤ n
  ps : Red O p 0
  qs : Red O q 0
  seven : Red O (d*7) (x 0)
  pp : Red O (d*p^2) (x 1)
  pq : Red O (d*(p*q)) (x 2)
  cube : Red O (d*q^3) (x 3)

variable {x : ℕ → ResidueField O}
  (fr : Frame O p q d n x) {r s : Layer}

/-- Exact specialization at the origin and at the comparison scale. -/
def Tracks (_ : Frame O p q d n x) (r : Layer) (a : K) : Prop :=
  Red O a r.c ∧ ∃ y, Packs n x r.lin y ∧ Red O (d*(a-r.ref p q)) y

include fr in
theorem Frame.ref (r : Layer) : Red O (r.ref p q) r.c := by
  simpa [Layer.ref] using (((Red.int O r.c).add ((Red.int O r.s).mul fr.ps)).add
    ((Red.int O r.t).mul fr.qs)).add ((Red.int O r.w).mul (fr.qs.pow 2))

theorem Frame.num (j : ℕ) : Tracks fr (j:Layer) (j:K) := by
  change Tracks fr (Layer.num j) _
  exact ⟨by simpa [Layer.num] using Red.nat O j,_,Packs.zero _ _,
    by simpa [Layer.ref,Layer.num] using Red.zero O⟩

variable {fr}

theorem Tracks.add (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r+s) (a+b) := by
  obtain ⟨ha,_,hx,hu⟩ := hr
  obtain ⟨hb,_,hy,hv⟩ := hs
  change Tracks fr (r.add s) _
  refine ⟨by simpa [Layer.add] using ha.add hb,_,hx.add hy,?_⟩
  convert hu.add hv using 1
  simp only [Layer.add,Layer.ref,Int.cast_add]
  ring

variable [CharP (ResidueField O) 7]

theorem Tracks.neg (hr : Tracks fr r a) : Tracks fr r.neg (-a) := by
  obtain ⟨ha,_,hx,hu⟩ := hr
  refine ⟨by simpa [Layer.neg] using ha.neg,_,hx.scale (-1),?_⟩
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
  convert hu.neg using 1
  simp only [Layer.neg,Layer.ref,Int.cast_neg]
  ring

theorem Tracks.sub (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r-s) (a-b) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.neg

set_option maxHeartbeats 600000 in
theorem Tracks.mul (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r*s) (a*b) := by
  obtain ⟨ha,_,hx,hu⟩ := hr
  obtain ⟨hb,_,hy,hv⟩ := hs
  have hn := fr.enough
  change Tracks fr (r.prod s) _
  refine ⟨by simpa [Layer.prod] using ha.mul hb,_,((hy.scale r.c).add (hx.scale s.c)).add
    (((Packs.axis x (by omega : 1 < n)).scale (r.s*s.s)).add
      (((Packs.axis x (by omega : 2 < n)).scale (r.s*s.t+r.t*s.s)).add
      ((Packs.axis x (by omega : 3 < n)).scale (r.w*s.t+r.t*s.w)))),?_⟩
  have hh := (((fr.ref r).mul hv).add (hb.mul hu)).add
    (((Red.int O (r.s*s.s)).mul fr.pp).add (((Red.int O (r.s*s.t+r.t*s.s)).mul fr.pq).add
      ((Red.int O (r.w*s.t+r.t*s.w)).mul fr.cube)))
  have ht := hh.add ((((Red.int O (r.s*s.w+r.w*s.s)).mul fr.pq).add
    ((Red.int O (r.w*s.w)).mul fr.cube)).mul fr.qs)
  rw [mul_zero,add_zero] at ht
  convert ht using 1
  simp only [Layer.prod,Layer.ref,Int.cast_add,Int.cast_mul]
  ring

end Tangent

end J2.ThreeNinetyOne.Eleven
