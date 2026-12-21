module

public import J2.ThreeNinetyOne.Eleven.SingleNormal

/-! # Sparse reference polynomials at a common valuation scale -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

/-- A sparse reference polynomial in parameters of positive valuation, together
with the residue of the linear error in the original unknowns. -/
structure Expansion where
  c : ℤ
  ref : Check.Sum
  lin : Word

def Expansion.num (i : ℕ) : Expansion :=
  ⟨i,Check.emit 1 i [],lit 0⟩

def Expansion.add (r s : Expansion) : Expansion :=
  ⟨r.c+s.c,Check.add r.ref s.ref,Check.Packed.plus r.lin s.lin⟩

def Expansion.neg (r : Expansion) : Expansion :=
  ⟨-r.c,Check.times (1,-1) r.ref,scaleWord (-1) r.lin⟩

def Expansion.prod (r s : Expansion) : Expansion :=
  ⟨r.c*s.c,Check.mul r.ref s.ref,
    Check.Packed.plus (scaleWord r.c s.lin) (scaleWord s.c r.lin)⟩

instance : Add Expansion := ⟨Expansion.add⟩
instance : Sub Expansion := ⟨fun a b => a.add b.neg⟩
instance : Mul Expansion := ⟨Expansion.prod⟩
instance : NatCast Expansion := ⟨Expansion.num⟩

/-- Each generator is a monomial label and the index of its scaled residue. -/
structure Scale (O : ValuationSubring K) (σ : ℕ → K) (d : K)
    (n : ℕ) (x : ℕ → ResidueField O) (gs : List (ℕ × ℕ)) : Prop where
  pos : 0 < n
  small : ∀ i, Red O (σ i) 0
  seven : Red O (d*7) (x 0)
  gen : ∀ g ∈ gs, g.2 < n ∧ Red O (d*Check.value σ g.1) (x g.2)

variable (fr : Scale O σ d n x gs) {r s : Expansion}

def Follows (_ : Scale O σ d n x gs) (r : Expansion) (a : K) : Prop :=
  Red O a r.c ∧ Red O (Check.eval σ r.ref) r.c ∧
    ∃ y, Packs n x r.lin y ∧ Red O (d*(a-Check.eval σ r.ref)) y

theorem Scale.num (i : ℕ) : Follows fr (i:Expansion) (i:K) := by
  change Follows fr (Expansion.num i) _
  have he : Check.eval σ (Expansion.num i).ref = (i:K) := by
    rw [Expansion.num,Check.eval_emit,Check.eval,Check.value_one,Int.cast_natCast,mul_one,add_zero]
  refine ⟨?_,?_,_,Packs.zero _ _,?_⟩
  · simpa [Expansion.num] using Red.nat O i
  · rw [he]
    simpa [Expansion.num] using Red.nat O i
  rw [he,sub_self,mul_zero]
  exact Red.zero O

variable {fr}

theorem Follows.add (hr : Follows fr r a) (hs : Follows fr s b) :
    Follows fr (r+s) (a+b) := by
  obtain ⟨ha,ha',_,hx,hu⟩ := hr
  obtain ⟨hb,hb',_,hy,hv⟩ := hs
  change Follows fr (r.add s) _
  refine ⟨by simpa [Expansion.add] using ha.add hb,
    by simpa [Expansion.add,Check.eval_add] using ha'.add hb',_,hx.add hy,?_⟩
  convert hu.add hv using 1
  simp only [Expansion.add,Check.eval_add]
  ring

variable [CharP (ResidueField O) 7]

theorem Follows.neg (hr : Follows fr r a) : Follows fr r.neg (-a) := by
  obtain ⟨ha,ha',_,hx,hu⟩ := hr
  have he : Check.eval σ r.neg.ref = -Check.eval σ r.ref := by
    simp [Expansion.neg,Check.eval_times,Check.value_one]
  refine ⟨by simpa [Expansion.neg] using ha.neg,?_,_,hx.scale (-1),?_⟩
  · rw [he]
    simpa [Expansion.neg] using ha'.neg
  rw [he]
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul]
  convert hu.neg using 1
  ring

theorem Follows.sub (hr : Follows fr r a) (hs : Follows fr s b) :
    Follows fr (r-s) (a-b) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.neg

theorem Follows.mul (hr : Follows fr r a) (hs : Follows fr s b) :
    Follows fr (r*s) (a*b) := by
  obtain ⟨ha,ha',_,hx,hu⟩ := hr
  obtain ⟨hb,hb',_,hy,hv⟩ := hs
  change Follows fr (r.prod s) _
  refine ⟨by simpa [Expansion.prod] using ha.mul hb,
    by simpa [Expansion.prod,Check.eval_mul] using ha'.mul hb',_,
    (hy.scale r.c).add (hx.scale s.c),?_⟩
  convert (ha'.mul hv).add (hb.mul hu) using 1
  simp only [Expansion.prod,Check.eval_mul]
  ring

theorem Scale.rules (fr : Scale O σ d n x gs) : Rules (Follows fr) :=
  ⟨fr.num,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => h.mul h'⟩

end Single

end J2.ThreeNinetyOne.Eleven
