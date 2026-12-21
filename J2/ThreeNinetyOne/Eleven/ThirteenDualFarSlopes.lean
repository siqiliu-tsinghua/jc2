module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualFarActive

/-! # The first pole order forces two possible ratios -/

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

set_option maxRecDepth 12000
set_option Elab.async false

theorem clip42 : fits 1 (rhs (42+0)) ∧
    crop (keep 1) (rhs (42+0)) =
    [((0,0,0,1,0,1,0),4),((2,0,0,0,0,1,0),3)] := by decide +kernel

theorem clip46 : fits 1 (rhs (42+4)) ∧
    crop (keep 1) (rhs (42+4)) =
    [((0,1,0,0,0,1,0),4),((0,1,0,0,0,0,1),6),((0,0,1,0,0,1,0),6),((0,0,0,1,0,1,0),5),((0,0,0,1,0,0,1),1),((2,0,0,0,0,1,0),2),((2,0,0,0,0,0,1),4)] := by decide +kernel

theorem clip47 : fits 1 (rhs (42+5)) ∧
    crop (keep 1) (rhs (42+5)) =
    [((0,1,0,0,0,1,0),5),((0,1,0,0,0,0,1),4),((0,0,1,0,0,1,0),6),((0,0,1,0,0,0,1),5),((0,0,0,1,0,1,0),1),((0,0,0,1,0,0,1),6),((2,0,0,0,0,0,1),5)] := by decide +kernel

theorem clip48 : fits 1 (rhs (42+6)) ∧
    crop (keep 1) (rhs (42+6)) =
    [((0,1,0,0,0,1,0),5),((0,1,0,0,0,0,1),4),((0,0,1,0,0,1,0),4),((0,0,0,1,0,1,0),4),((2,0,0,0,0,1,0),3),((2,0,0,0,0,0,1),4)] := by decide +kernel

theorem clip50 : fits 1 (rhs (42+8)) ∧
    crop (keep 1) (rhs (42+8)) =
    [((0,0,1,0,0,1,0),3),((0,0,1,0,0,0,1),4),((0,0,0,1,0,1,0),3),((0,0,0,1,0,0,1),5),((2,0,0,0,0,1,0),4),((2,0,0,0,0,0,1),1)] := by decide +kernel

theorem clip51 : fits 1 (rhs (42+9)) ∧
    crop (keep 1) (rhs (42+9)) =
    [((0,0,0,1,0,1,0),4),((2,0,0,0,0,1,0),2)] := by decide +kernel

theorem slopes [CharP K 7] {s t a b i j : K}
    (hn : i = 0 → j = 0 → False) (hv : s = 0 → t = 0 → a = 0 → b = 0 → False)
    (h₀ : 4*b*i+3*s*i = 0)
    (h₄ : 4*t*i+6*t*j+6*a*i+5*b*i+b*j+2*s*i+4*s*j = 0)
    (h₅ : 5*t*i+4*t*j+6*a*i+5*a*j+b*i+6*b*j+5*s*j = 0)
    (h₆ : 5*t*i+4*t*j+4*a*i+4*b*i+3*s*i+4*s*j = 0)
    (h₈ : 3*a*i+4*a*j+3*b*i+5*b*j+4*s*i+s*j = 0)
    (h₉ : 4*b*i+2*s*i = 0) :
    i ≠ 0 ∧ s = 0 ∧ b = 0 ∧ t ≠ 0 ∧ ((j = 4*i ∧ a = 0) ∨ (j = i ∧ a = 3*t)) := by
  have h7 : (7:K) = 0 := CharP.cast_eq_zero K 7
  have hi : i ≠ 0 := by
    intro he
    have hj := hn he
    subst i
    have ht : t*j = 0 := by
      linear_combination -2*h₄-h₅-h₆+3*h₈+(3*t-a-b+2*s)*j*h7
    have ha : a*j = 0 := by
      linear_combination 2*h₄-h₅-2*h₆-2*h₈+(2*a+2*b+s)*j*h7
    have hb : b*j = 0 := by
      linear_combination -2*h₄+2*h₅+h₆+h₈-(2*a+2*b+s)*j*h7
    have hs : s*j = 0 := by
      linear_combination 2*h₄+h₅+3*h₆-3*h₈-(4*t-a-b+3*s)*j*h7
    exact hv ((mul_eq_zero.mp hs).resolve_right hj) ((mul_eq_zero.mp ht).resolve_right hj)
      ((mul_eq_zero.mp ha).resolve_right hj) ((mul_eq_zero.mp hb).resolve_right hj)
  have hs : s*i = 0 := by linear_combination h₀-h₉
  have hb : 4*(b*i) = 0 := by linear_combination h₉-2*hs
  have hs' := (mul_eq_zero.mp hs).resolve_right hi
  have hb' := (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (char_ne 4 (by decide)))).resolve_right hi
  subst s b
  refine ⟨hi,rfl,rfl,?_⟩
  have hz : 4*(a*(j-i)) = 0 := by linear_combination h₈-a*i*h7
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (char_ne 4 (by decide))) with ha|hj
  · subst a
    have ht : t ≠ 0 := fun he => hv rfl he rfl rfl
    have hj : t*(j-4*i) = 0 := by linear_combination -h₄+t*j*h7
    exact ⟨ht,.inl ⟨sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_left ht),rfl⟩⟩
  have hj' := sub_eq_zero.mp hj
  subst j
  have ha : (a-3*t)*i = 0 := by linear_combination -h₄+(t+a)*i*h7
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hi)
  exact ⟨fun ht => hv rfl ht (by rw [he,ht,mul_zero]) rfl,.inr ⟨rfl,he⟩⟩

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]

theorem Frame.slopes (fr : Frame O h v z ξ δ p e S T A B F η R) :
    η.j ≠ 0 ∧ η.s = 0 ∧ η.b = 0 ∧ η.t ≠ 0 ∧
      ((η.k = 4*η.j ∧ η.a = 0) ∨ (η.k = η.j ∧ η.a = 3*η.t)) := by
  have h₀ := fr.response (by decide) clip42.1
  rw [clip42.2] at h₀
  have h₄ := fr.response (by decide) clip46.1
  rw [clip46.2] at h₄
  have h₅ := fr.response (by decide) clip47.1
  rw [clip47.2] at h₅
  have h₆ := fr.response (by decide) clip48.1
  rw [clip48.2] at h₆
  have h₈ := fr.response (by decide) clip50.1
  rw [clip50.2] at h₈
  have h₉ := fr.response (by decide) clip51.1
  rw [clip51.2] at h₉
  simp only [sumTerms,lead,slot,ne_eq,not_true_eq_false,Nat.one_ne_zero,not_false_eq_true,
    ↓reduceIte,pow_zero,pow_one,Nat.cast_ofNat,Nat.cast_one,add_zero,mul_one,one_mul] at h₀ h₄ h₅ h₆ h₈ h₉
  exact Far.slopes fr.big.active fr.nonzero
    (by linear_combination h₀) (by linear_combination h₄) (by linear_combination h₅)
    (by linear_combination h₆) (by linear_combination h₈) (by linear_combination h₉)

end Far

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
