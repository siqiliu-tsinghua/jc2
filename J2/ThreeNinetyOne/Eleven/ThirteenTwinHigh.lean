module

public import J2.ThreeNinetyOne.Eleven.ThirteenTwinLow
import J2.ThreeNinetyOne.Eleven.ResponsePole
import J2.Good.Primitive

/-! # The coefficient at 42 of the seventh power of the root -/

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

theorem integral (hh : Match (Red O) 55 h.coeff (shape (ResidueField O))) :
    ∃ g G, RedPoly O g G ∧ Agree 49 h g ∧ g.natDegree ≤ 48 := by
  let g := h %ₘ X^49
  have hx : (X:K[X])^49 ≠ 1 := by
    intro he
    have ht := congrArg natDegree he
    rw [natDegree_X_pow,natDegree_one] at ht
    contradiction
  have ha : Agree 49 h g :=
    ⟨h /ₘ X^49,sub_eq_iff_eq_add'.mpr (modByMonic_add_div h (X^49)).symm⟩
  have hd : g.natDegree < 49 := by
    simpa only [natDegree_X_pow] using natDegree_modByMonic_lt h (monic_X_pow 49) hx
  obtain ⟨G,hg⟩ := RedPoly.of_integral (A:=O) (f:=g) (by
    intro j
    by_cases hj : j < 49
    · rw [← ha.coeff hj]
      exact (hh j (by omega)).mem
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact O.zero_mem)
  exact ⟨g,G,hg,ha,by omega⟩

/-- The cross terms of a seventh power have a common factor seven. -/
theorem seventh (hf : RedPoly O f F) (hg : RedPoly O g G) :
    ∃ w W, RedPoly O w W ∧ (f+g)^7 = f^7+g^7+7*w := by
  refine ⟨_,_,((hf.mul hg).mul (hf.add hg)).mul
    ((((hf.pow 2).add (hf.mul hg)).add (hg.pow 2)).pow 2),?_⟩
  ring

theorem power (hh : Match (Red O) 55 h.coeff (shape (ResidueField O))) :
    ∃ w W, RedPoly O w W ∧
      ∀ j, 39 ≤ j → j ≤ 42 →
        (h^7).coeff j = (if j = 42 then h.coeff 6^7 else 0) + 7*w.coeff j := by
  obtain ⟨g,G,hg,ha,_⟩ := integral hh
  obtain ⟨t,ht,hd⟩ := prefix_six g
  obtain ⟨T,hr⟩ := RedPoly.of_integral (A:=O) (f:=t) (by
    intro j
    by_cases hj : j < 6
    · rw [← ht.coeff hj]
      exact (hg.coeff j).mem
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact O.zero_mem)
  obtain ⟨w,W,hw,he⟩ := seventh hr (hg.sub hr)
  rw [add_sub_cancel] at he
  obtain ⟨r,heq⟩ := ht
  have h₀ : r.coeff 0 = h.coeff 6 := by
    rw [ha.coeff (by decide : 6 < 49),← coeff_X_pow_mul r 6 0,← heq,
      coeff_sub,coeff_eq_zero_of_natDegree_lt (show t.natDegree < 0+6 by omega),sub_zero]
  rw [heq,mul_pow,← pow_mul,show 6*7 = 42 from rfl] at he
  refine ⟨_,_,hw,fun j hj hj' => ?_⟩
  have hdt : (t^7).natDegree < j := by rw [natDegree_pow]; omega
  rw [(ha.pow 7).coeff (by omega : j < 49),he,coeff_add,coeff_add,
    coeff_eq_zero_of_natDegree_lt hdt,zero_add,← map_ofNat C 7,coeff_C_mul]
  by_cases eq : j = 42
  · subst j
    rw [ite_eq_left rfl,show 42 = 0+42 from rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero,
      eval_pow,← coeff_zero_eq_eval_zero,h₀]
  rw [ite_eq_right eq,coeff_X_pow_mul',ite_eq_right (by omega)]

theorem euler [CharZero K] (h : K[X]) :
    conv (pow6 h.coeff) (der h.coeff) 42 = 6*(h^7).coeff 42 := by
  rw [pow6_eq,der_eq,conv_eq]
  have he := radial_coeff (h^7) 42
  rw [show GD.radial (h^7) = C 7 * (h^6 * GD.radial h) by
    simp [GD.radial,derivative_pow]; ring,coeff_C_mul] at he
  norm_num at he
  linear_combination he/7

theorem quotient [CharZero K] (h₀ : h.coeff 0 = 1) (h₁ : h.coeff 1 = 5) :
    takeRow h.coeff (high2 h.coeff) = 6*(h^7).coeff 42 -
      5*(h^7).coeff 41 - (2*h.coeff 2-25)*(h^7).coeff 40 -
      (3*h.coeff 3-15*h.coeff 2+125)*(h^7).coeff 39 := by
  have hq : conv (pow6 h.coeff) h.coeff = (h^7).coeff := by
    rw [pow6_eq,conv_eq,← pow_succ]
  norm_num [takeRow,thirdSlot,high2,acc,h₀,h₁,hq,euler]
  ring

theorem high₂ [CharZero K] (h₀ : h.coeff 0 = 1) (h₁ : h.coeff 1 = 5)
    (hh : Match (Red O) 55 h.coeff (shape (ResidueField O))) :
    ∃ a A, Red O a A ∧ takeRow h.coeff (high2 h.coeff) = 6*h.coeff 6^7 + 7*a := by
  obtain ⟨w,W,hw,he⟩ := power hh
  have hp := hh 2 (by decide)
  have hq := hh 3 (by decide)
  refine ⟨_,_,((((Red.ofNat O 6).mul (hw.coeff 42)).sub ((Red.ofNat O 5).mul
    (hw.coeff 41))).sub ((((Red.ofNat O 2).mul hp).sub (Red.ofNat O 25)).mul
      (hw.coeff 40))).sub (((((Red.ofNat O 3).mul hq).sub ((Red.ofNat O 15).mul hp)).add
        (Red.ofNat O 125)).mul (hw.coeff 39)),?_⟩
  rw [quotient h₀ h₁,he 42 (by decide) le_rfl,he 41 (by decide) (by decide),
    he 40 (by decide) (by decide),he 39 le_rfl (by decide)]
  norm_num
  ring

end Twin

end Thirteen

end J2.ThreeNinetyOne.Eleven
