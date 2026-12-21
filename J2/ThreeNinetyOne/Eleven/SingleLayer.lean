module

public import J2.ThreeNinetyOne.Eleven.SingleRead

/-! # Packed reference arithmetic and first-order errors -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.Box
namespace Wide

variable {σ : ℕ → K} {x : ℕ → ResidueField O} {gs : List (ℕ × ℕ)}

open Check.Packed Tangent

variable {L : Layout} {fr : Scale O σ d n x gs}


structure Layer (L : Layout) where
  c : ℤ
  ref : Code
  lin : Word

variable {r s : Layer L}

def Layer.num (i : ℕ) : Layer L := ⟨i,atom L 0 0 0 0 i,lit 0⟩

def Layer.add (r s : Layer L) : Layer L :=
  ⟨r.c+s.c,Code.plus r.ref s.ref,Check.Packed.plus r.lin s.lin⟩

/-- Negation is performed with the positive multiplier 48. The
difference is a multiple of 49, zero even after division by the scale. -/
def Layer.neg (r : Layer L) : Layer L :=
  ⟨-r.c,times L (atom L 0 0 0 0 48) r.ref,scaleWord (-1) r.lin⟩

def Layer.prod (r s : Layer L) : Layer L :=
  ⟨r.c*s.c,times L r.ref s.ref,Check.Packed.plus (scaleWord r.c s.lin) (scaleWord s.c r.lin)⟩

instance : Add (Layer L) := ⟨Layer.add⟩
instance : Sub (Layer L) := ⟨fun a b => a.add b.neg⟩
instance : Mul (Layer L) := ⟨Layer.prod⟩
instance : NatCast (Layer L) := ⟨Layer.num⟩

def Tracks (_ : Scale O σ d n x gs) (r : Layer L) (a : K) : Prop :=
  Red O a r.c ∧ ∃ b, Encodes L σ r.ref b ∧ Red O b r.c ∧
    ∃ y, Packs n x r.lin y ∧ Red O (d*(a-b)) y

theorem constant (L : Layout) (σ : ℕ → K) (i : ℕ) :
    Encodes L σ (atom L 0 0 0 0 i) i := by
  simpa only [eval_key,pow_zero,mul_one] using atom_ok L σ 0 0 0 0 i

theorem num (fr : Scale O σ d n x gs) (i : ℕ) : Tracks fr (i:Layer L) (i:K) := by
  change Tracks fr (Layer.num i) _
  have hv : Red O (i:K) (Layer.num (L:=L) i).c := by
    simpa only [Layer.num,Int.cast_natCast] using Red.nat O i
  exact ⟨hv,_,constant L σ i,hv,_,Packs.zero _ _,by rw [sub_self,mul_zero];exact Red.zero O⟩

theorem Tracks.add (hr : Tracks fr r a) (hs : Tracks fr s b) :
    Tracks fr (r+s) (a+b) := by
  obtain ⟨ha,u,hu,ha',_,hx,hp⟩ := hr
  obtain ⟨hb,v,hv,hb',_,hy,hq⟩ := hs
  change Tracks fr (r.add s) _
  refine ⟨by simpa [Layer.add] using ha.add hb,_,hu.add hv,
    by simpa [Layer.add] using ha'.add hb',_,hx.add hy,?_⟩
  convert hp.add hq using 1
  ring

variable [CharP (ResidueField O) 7]

theorem Tracks.neg (hr : Tracks fr r a) : Tracks fr r.neg (-a) := by
  obtain ⟨ha,u,hu,ha',_,hx,hp⟩ := hr
  have h₇ : (7:ResidueField O) = 0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField O) 7
  have h₄ : (48:ResidueField O) = -1 := by
    linear_combination 7 * h₇
  refine ⟨by simpa [Layer.neg] using ha.neg,_,(constant L σ 48).mul hu,?_,_,hx.scale (-1),?_⟩
  · simpa only [Nat.cast_ofNat,h₄,neg_one_mul,Layer.neg,Int.cast_neg] using
      (Red.nat O 48).mul ha'
  have ht := hp.neg.sub (((Red.nat O 7).mul fr.seven).mul ha')
  simp only [Nat.cast_ofNat,h₇,zero_mul,sub_zero] at ht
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
  refine ⟨by simpa [Layer.prod] using ha.mul hb,_,hu.mul hv,
    by simpa [Layer.prod] using ha'.mul hb',_,(hy.scale r.c).add (hx.scale s.c),?_⟩
  convert (ha'.mul hq).add (hb.mul hp) using 1
  ring

theorem rules (fr : Scale O σ d n x gs) : Rules (Tracks (L:=L) fr) :=
  ⟨num fr,fun h h' => h.add h',fun h h' => h.sub h',fun h h' => h.mul h'⟩

end Wide

end Single

end J2.ThreeNinetyOne.Eleven
