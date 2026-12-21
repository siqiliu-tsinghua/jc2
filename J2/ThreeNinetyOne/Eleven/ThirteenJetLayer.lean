module

public import J2.ThreeNinetyOne.Eleven.ThirteenJet

/-! # Linearization at the three relevant orders -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Single.Wide Check.Packed Tangent Check.Box
namespace Jet

variable {ξ : Point K} {x : ℕ → ResidueField O}


inductive Mode where
  | top
  | square
  | cube
  deriving DecidableEq

def cap : Mode → ℕ
  | .top => 7
  | .square => 4
  | .cube => 6

def early : Mode → Mon → Bool
  | .top, _ => false
  | .square, m => 0 < m.1 + m.2.1
  | .cube, m => 0 < m.1 + m.2.1 + m.2.2.2.1

def left : Mode → Mon
  | .top => (7,0,0,0,0)
  | .square => (0,0,0,2,0)
  | .cube => (0,0,3,0,0)

def right : Mode → Mon
  | .top => (0,7,0,0,0)
  | .square => (0,0,0,2,0)
  | .cube => (0,0,0,0,3)

def factor (g : Mode) (m : Mon) : ℕ :=
  if cap g < weight m ∨ (weight m = cap g ∧ early g m) ∨ m = left g ∨ m = right g
  then 1 else 7

def coord (g : Mode) (m : Mon) : Word :=
  if m = 0 then Tangent.axis 0 else if m = left g then Tangent.axis 1
  else if m = right g then Tangent.axis 2 else lit 0

variable {γ : Mode}

structure Frame (γ : Mode) (O : ValuationSubring K) (ξ : Point K) (d : K) (n : ℕ)
    (x : ℕ → ResidueField O) : Prop where
  large : Red O (d*49) 0
  drop : ∀ m ∉ slots, Red O (d*ξ.value m) 0
  keep : ∀ m ∈ slots, ∃ y, Packs n x (coord γ m) y ∧ Red O (d*((factor γ m:K)*ξ.value m)) y
  small : Red O ξ.s 0 ∧ Red O ξ.t 0 ∧ Red O ξ.a 0 ∧ Red O ξ.b 0 ∧ Red O ξ.c 0

def Stores (ξ : Point K) (r : Code) (a : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval radix ≡ r.value [MOD layout.bank] ∧ f.eval 1 = r.mass ∧ Rep ξ f a

def atom (m : Mon) (i : ℕ) := Wide.atom layout 0 0 0 (index m) i

theorem atom_ok (ξ : Point K) (m : Mon) (i : ℕ) : Stores ξ (atom m i) (i*ξ.value m) := by
  refine ⟨monomial (index m) i,?_,?_,.atom _ _⟩
  · simp [atom,Wide.atom,Code.index,layout,← C_mul_X_pow_eq_monomial,Nat.ModEq]
  simp [atom,Wide.atom,← C_mul_X_pow_eq_monomial]

theorem constant (ξ : Point K) (i : ℕ) :
    Stores ξ (Wide.atom layout 0 0 0 0 i) i := by
  have hv : ξ.value 0 = 1 := by simp [Point.value]
  have h := atom_ok ξ 0 i
  rw [hv,mul_one] at h
  exact h

theorem Stores.add {r s : Code} (hr : Stores ξ r a) (hs : Stores ξ s b) :
    Stores ξ (Code.plus r s) (a+b) := by
  obtain ⟨f,hf,h₁,h₂⟩ := hr
  obtain ⟨g,hg,k₁,k₂⟩ := hs
  exact ⟨f+g,by rw [Polynomial.eval_add]; exact hf.add hg,
    by rw [Polynomial.eval_add,h₁,k₁];rfl,.plus h₂ k₂⟩

theorem Stores.mul {r s : Code} (hr : Stores ξ r a) (hs : Stores ξ s b) :
    Stores ξ (times layout r s) (a*b) := by
  obtain ⟨f,hf,h₁,h₂⟩ := hr
  obtain ⟨g,hg,k₁,k₂⟩ := hs
  refine ⟨f*g,?_,by rw [Polynomial.eval_mul,h₁,k₁];rfl,h₂.mul k₂⟩
  rw [Polynomial.eval_mul]
  exact (hf.mul hg).trans (Nat.mod_modEq _ _).symm

variable {fr : Frame γ O ξ d n x} {r s : Wide.Layer layout}

def Tracks (_ : Frame γ O ξ d n x) (r : Wide.Layer layout) (a : K) : Prop :=
  Red O a r.c ∧ ∃ b, Stores ξ r.ref b ∧ Red O b r.c ∧
    ∃ y, Packs n x r.lin y ∧ Red O (d*(a-b)) y

theorem num (fr : Frame γ O ξ d n x) (i : ℕ) : Tracks fr (i:Wide.Layer layout) (i:K) := by
  change Tracks fr (Wide.Layer.num i) _
  have hv : Red O (i:K) (Wide.Layer.num (L:=layout) i).c := by
    simpa only [Wide.Layer.num,Int.cast_natCast] using Red.nat O i
  exact ⟨hv,_,constant ξ i,hv,_,Packs.zero _ _,by rw [sub_self,mul_zero];exact Red.zero O⟩

theorem Tracks.add (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r+s) (a+b) := by
  obtain ⟨ha,u,hu,ha',_,hx,hp⟩ := hr
  obtain ⟨hb,v,hv,hb',_,hy,hq⟩ := hs
  change Tracks fr (r.add s) _
  refine ⟨by simpa [Wide.Layer.add] using ha.add hb,_,hu.add hv,
    by simpa [Wide.Layer.add] using ha'.add hb',_,hx.add hy,?_⟩
  convert hp.add hq using 1
  ring

variable [CharP (ResidueField O) 7]

theorem Tracks.neg (hr : Tracks fr r a) : Tracks fr r.neg (-a) := by
  obtain ⟨ha,u,hu,ha',_,hx,hp⟩ := hr
  have h₇ : (7:ResidueField O) = 0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField O) 7
  have h₄ : (48:ResidueField O) = -1 := by
    linear_combination 7 * h₇
  refine ⟨by simpa [Wide.Layer.neg] using ha.neg,_,(constant ξ 48).mul hu,?_,_,hx.scale (-1),?_⟩
  · simpa only [Nat.cast_ofNat,h₄,neg_one_mul,Wide.Layer.neg,Int.cast_neg] using
      (Red.nat O 48).mul ha'
  have ht := hp.neg.sub (fr.large.mul ha')
  simp only [zero_mul,sub_zero] at ht
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,Nat.cast_ofNat]
  convert ht using 1
  ring

theorem Tracks.sub (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r-s) (a-b) := by
  rw [sub_eq_add_neg]
  exact hr.add hs.neg

theorem Tracks.mul (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r*s) (a*b) := by
  obtain ⟨ha,u,hu,ha',_,hx,hp⟩ := hr
  obtain ⟨hb,v,hv,hb',_,hy,hq⟩ := hs
  change Tracks fr (r.prod s) _
  refine ⟨by simpa [Wide.Layer.prod] using ha.mul hb,_,hu.mul hv,
    by simpa [Wide.Layer.prod] using ha'.mul hb',_,(hy.scale r.c).add (hx.scale s.c),?_⟩
  convert (ha'.mul hq).add (hb.mul hp) using 1
  ring

theorem rules (fr : Frame γ O ξ d n x) : Rules (Tracks fr) :=
  ⟨num fr,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => h.mul h'⟩

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
