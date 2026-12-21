module

public import J2.ThreeNinetyOne.Eleven.ThirteenTwinHigh

/-! # Coupling the first inverse multiplier to the sixth root coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
namespace Twin
variable [CharZero K]

theorem first_eq (y : Simultaneous h v z c e) (h₁ : h.coeff 1 = 5) :
    z * factor₂ v z (h.coeff 2) (h.coeff 3) +
      7 * rest₂ v z (h.coeff 2) (h.coeff 3) (h.coeff 4) (h.coeff 5) =
    c*(37*38)*takeRow h.coeff (high2 h.coeff) := by
  have hm := y.mean
  unfold meanSlot at hm
  rw [Center.expand] at hm
  have h₀ : meanAux h.coeff 1 v 6 0 = 43 := by norm_num [meanAux,move,back,acc,y.one]
  rw [h₀] at hm
  have ht := (mul_eq_zero.mp hm).resolve_left (by norm_num)
  have hs (i : ℕ) (hi : i < 10) :
      low2 h.coeff 1 v z (2+i) = c*(37*38)*high2 h.coeff i := by
    have he := y.two i hi
    unfold row2 at he
    linear_combination 37*38*he
  rw [← low h.coeff y.one h₁,ht,mul_zero,add_zero,takeRow,thirdSlot,takeRow,thirdSlot]
  simp only [hs 0 (by decide),hs 1 (by decide),hs 2 (by decide),hs 3 (by decide)]
  ring

variable [CharP (ResidueField O) 7]

theorem coupling (y : Simultaneous h v z c e) (h₁ : h.coeff 1 = 5)
    (hh : Match (Red O) 55 h.coeff (shape (ResidueField O)))
    (hv : Red O v 1) (hz : Red O z 0) (hc : c ∉ O) :
    ∃ d a A, Red O d 4 ∧ Red O a A ∧ z*c⁻¹ = d*h.coeff 6^7 + 7*a := by
  have hn : c ≠ 0 := fun he => hc (he.symm ▸ O.zero_mem)
  have hp := hh 2 (by decide)
  have hq := hh 3 (by decide)
  rw [shape,show entry 2 = 3 by decide,Int.cast_ofNat] at hp
  rw [shape,show entry 3 = 3 by decide,Int.cast_ofNat] at hq
  obtain ⟨b,B,hb,he⟩ := high₂ y.one h₁ hh
  have hr := remainder hv hz hp hq (hh 4 (by decide)) (hh 5 (by decide))
  have hk := leading hv hz hp hq
  have hk' := hk.inv (char_ne 2 (by decide))
  have hD := (Red.ofNat O 37).mul (Red.ofNat O 38)
  refine ⟨37*38*6*(factor₂ v z (h.coeff 2) (h.coeff 3))⁻¹,_,_,?_,(((hD.mul hb).sub (hr.mul (Red.reciprocal hc))).mul hk'),?_⟩
  · have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
    have hr := (hD.mul (Red.ofNat O 6)).mul hk'
    have hd : (37:ResidueField O)*38*6*2⁻¹ = 4 := by
      apply mul_right_cancel₀ (show (2:ResidueField O) ≠ 0 from char_ne 2 (by decide))
      rw [mul_assoc,inv_mul_cancel₀ (char_ne 2 (by decide))]
      linear_combination 1204*h₇
    rwa [hd] at hr
  have ht := first_eq y h₁
  rw [he] at ht
  have := hk.ne (char_ne 2 (by decide))
  field_simp
  linear_combination ht

end Twin

theorem Setup.coupling [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (y : Setup O f g h u v z c e U V Z) :
    ∃ d a A, Red O d 4 ∧ Red O a A ∧ z/u^2*c⁻¹ = d*h.coeff 6^7 + 7*a := by
  have hv : Red O (v/u) 1 := by
    simpa only [sub_add_cancel,zero_add] using y.base.rw₀.add (Red.one O)
  exact Twin.coupling y.sys y.first y.root hv y.base.rz y.both_poles.1

end Thirteen

end J2.ThreeNinetyOne.Eleven
