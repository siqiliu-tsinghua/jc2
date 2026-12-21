module

public import J2.ThreeNinetyOne.Eleven.SepticSeriesRead

/-! # Reference inputs with a scaled error and a checked constant term -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed Check.Box
namespace Series

abbrev Terms := List (Mon × ℕ)

def coeffs (ξ : Point K) : Terms → K
  | [] => 0
  | (m,i)::l => i*ξ.value m + coeffs ξ l

def head : Terms → ℤ
  | [] => 0
  | (m,i)::l => (if index m = 0 then i else 0) + head l

def codes : Terms → Code
  | [] => atom 0 0
  | (m,i)::l => Code.plus (atom m i) (codes l)

def input (t : Terms) (w : Word) : Wide.Layer layout := ⟨head t,codes t,w⟩

variable {ξ : Point K} {x : ℕ → ResidueField O} {t' : Terms} {w' : Word}
    (fr : Frame O ξ d n x)

theorem stored (ξ : Point K) (t : Terms) : Stores ξ (codes t) (coeffs ξ t) := by
  induction t with
  | nil => simpa only [codes,coeffs,Nat.cast_zero,zero_mul] using atom_ok ξ 0 0
  | cons a _ ih =>
    obtain ⟨m,i⟩ := a
    exact (atom_ok ξ m i).add ih

include fr

theorem point_zero (m : Mon) :
    Red O (ξ.value m) (if index m = 0 then 1 else 0) := by
  obtain ⟨a,b,c,d,e⟩ := m
  obtain ⟨hp,hq,hr,hs,hz⟩ := fr.small
  have he := ((((hp.pow a).mul (hq.pow b)).mul (hr.pow c)).mul (hs.pow d)).mul (hz.pow e)
  split
  next ht =>
    simp only [index] at ht
    simpa only [Point.value,show a = 0 by omega,show b = 0 by omega,show c = 0 by omega,
      show d = 0 by omega,show e = 0 by omega,pow_zero,one_mul] using he
  next ht =>
    simp only [index] at ht
    have ha : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 := by omega
    rcases ha with ha|ha|ha|ha|ha <;> simpa only [Point.value,zero_pow ha,mul_zero,zero_mul] using he

theorem center (t : Terms) : Red O (coeffs ξ t) (head t) := by
  induction t with
  | nil => simpa [head,coeffs] using Red.zero O
  | cons a l ih =>
    obtain ⟨m,i⟩ := a
    simpa [coeffs,head,mul_ite] using ((Red.nat O i).mul (point_zero fr m)).add ih

theorem track (ha : Red O a (head t')) (hw : Packs n x w' A)
    (hr : Red O (d*(a-coeffs ξ t')) A) : Tracks fr (input t' w') a :=
  ⟨ha,_,stored _ _,center fr _,_,hw,hr⟩

theorem fixed (he : coeffs ξ t' = a) : Tracks fr (input t' (lit 0)) a := by
  subst a
  exact track fr (center fr _) (Packs.zero _ _) (by rw [sub_self,mul_zero]; exact Red.zero O)

theorem axis (hi : i < n) (he : x i = 0) :
    Tracks fr (input [] (Tangent.axis i)) 0 := by
  apply track fr _ (Packs.axis x hi)
  · simp only [coeffs,sub_zero,mul_zero,he]
    exact Red.zero O
  simpa [head] using Red.zero O

end Series

end Septic

end J2.ThreeNinetyOne.Eleven
