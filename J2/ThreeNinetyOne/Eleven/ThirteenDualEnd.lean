module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualFarBlock

/-! # Elimination at the second pole order excludes the thirteenth power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

variable {S T Q : ResidueField O} {m : Mon} {τ : Terms}

variable {δ : K} {I J : ResidueField O}

variable {ε : K} {R : ResidueField O}


variable {η : Point (ResidueField O)}

namespace Far

namespace Block

set_option maxRecDepth 12000

theorem clip42 : check (rhs (42+0)) ∧
    crop select (rhs (42+0)) =
    [((0,0,0,1,0,1,0),4),((2,0,0,0,0,1,0),3),((0,1,0,0,0,2,0),6),((0,1,0,0,0,1,1),3),((0,0,1,0,0,1,1),3),((0,0,0,1,0,2,0),1),((0,0,0,1,0,1,1),2)] := by decide +kernel

theorem clip43 : check (rhs (42+1)) ∧
    crop select (rhs (42+1)) =
    [((0,0,0,1,0,1,0),2),((2,0,0,0,0,1,0),4),((0,1,0,0,0,1,1),4),((0,0,1,0,0,2,0),4),((0,0,1,0,0,1,1),1),((0,0,0,1,0,2,0),4),((0,0,0,1,0,1,1),4)] := by decide +kernel

theorem clip51 : check (rhs (42+9)) ∧
    crop select (rhs (42+9)) =
    [((0,0,0,1,0,1,0),4),((2,0,0,0,0,1,0),2),((0,1,0,0,0,2,0),5),((0,0,1,0,0,2,0),3),((0,0,1,0,0,1,1),5),((0,0,0,1,0,1,1),2)] := by decide +kernel

theorem cancel [CharP K 7] {t a i j u v d : K} (hi : i ≠ 0) (ht : t ≠ 0)
    (hh : (j = 4*i ∧ a = 0) ∨ (j = i ∧ a = 3*t))
    (hn : u = 0 → v = 0 → d = 0 → False)
    (h₀ : 4*u*i+3*v*i+d*(6*t*i^2+3*t*i*j+3*a*i*j) = 0)
    (h₁ : 2*u*i+4*v*i+d*(4*t*i*j+4*a*i^2+a*i*j) = 0)
    (h₉ : 4*u*i+2*v*i+d*(5*t*i^2+3*a*i^2+5*a*i*j) = 0) : False := by
  have h7 : (7:K) = 0 := CharP.cast_eq_zero K 7
  have hz : 5*(d*(t*i^2)) = 0 := by
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · linear_combination -6*h₀+2*h₁+5*h₉+8*d*t*i^2*h7
    linear_combination -6*h₀+2*h₁+5*h₉-10*d*t*j^2*h7
  have hd := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (char_ne 5 (by decide)))).resolve_right
    (mul_ne_zero ht (pow_ne_zero _ hi))
  subst d
  have hv : v*i = 0 := by linear_combination h₀-h₉
  have hu : 4*(u*i) = 0 := by linear_combination h₉-2*hv
  exact hn ((mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (char_ne 4 (by decide)))).resolve_right hi)
    ((mul_eq_zero.mp hv).resolve_right hi) rfl

end Block

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Frame.impossible (fr : Frame O h v z ξ δ p e S T A B F η R) : False := by
  obtain ⟨d,U,V,D,bl⟩ := fr.select_block
  obtain ⟨hi,-,hb,ht,hr⟩ := fr.slopes
  have h₀ := bl.response fr (by decide) Block.clip42.1
  have h₁ := bl.response fr (by decide) Block.clip43.1
  have h₉ := bl.response fr (by decide) Block.clip51.1
  rw [Block.clip42.2] at h₀
  rw [Block.clip43.2] at h₁
  rw [Block.clip51.2] at h₉
  simp [sumTerms,Block.value,Block.bi,Block.ssi,lead,slot,hb] at h₀ h₁ h₉
  exact Block.cancel hi ht hr bl.active
    (by linear_combination h₀) (by linear_combination h₁) (by linear_combination h₉)

end Far

theorem impossible [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (y : Setup O f g h u v z c e U V Z) : False := by
  obtain ⟨_,_,_,_,_,_,_,st⟩ := adjust y
  obtain ⟨_,_,_,_,fr⟩ := Far.frame st
  exact fr.impossible

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
