module

public import J2.ThreeNinetyOne.Eleven.ThirteenFold
import J2.Good.Primitive

/-! # Controlling the translated coefficients above the discarded tail -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent DoubleMinus
namespace Fold
local notation "L" => Good.linear

def shift (f : K[X]) := f.comp (X-1)

theorem shift_line : shift (L (1:K)) = X := by
  simp [shift,linear]

theorem shift_mul (f g : K[X]) : shift (f*g) = shift f*shift g := mul_comp ..

theorem shift_pow (f : K[X]) (n : ℕ) : shift (f^n) = shift f^n := pow_comp ..

theorem shift_sub (f g : K[X]) : shift (f-g) = shift f-shift g := sub_comp ..

theorem degree (f : K[X]) : (shift f).natDegree ≤ f.natDegree := by
  unfold shift
  exact natDegree_comp_le.trans (by rw [← map_one C,natDegree_X_sub_C,mul_one])

theorem shifted (hf : RedPoly O f F) : RedPoly O (shift f) (shift F) :=
  hf.comp ((RedPoly.var O).sub (RedPoly.one O))

theorem inherit_red (df : f.natDegree < 49) (dF : F.natDegree < 49) (hg : RedPoly O g G)
    (ha : Agree 49 f g) (hb : Agree 49 F G) : RedPoly O f F := by
  apply RedPoly.of_coeff
  intro j
  by_cases hj : j < 49
  · rw [ha.coeff hj,hb.coeff hj]
    exact hg.coeff j
  rw [coeff_eq_zero_of_natDegree_lt (df.trans_le (by omega)),
    coeff_eq_zero_of_natDegree_lt (dF.trans_le (by omega))]
  exact Red.zero O

theorem tail (hf : RedPoly O f 0) : RedPoly O (f /ₘ X^49) 0 := by
  obtain ⟨f,rfl,he⟩ := hf
  refine ⟨f /ₘ X^49,?_,?_⟩
  · rw [map_divByMonic _ (monic_X_pow 49),Polynomial.map_pow,Polynomial.map_X]
  rw [map_divByMonic _ (monic_X_pow 49),he,zero_divByMonic]

variable [CharP (ResidueField O) 7]

/-- The tail starts at degree 49 before translation. Its contribution to
degrees 18 through 48 after translation is divisible by seven, with a
cofactor of zero residue. -/
theorem tail_shift (hf : RedPoly O f 0) (df : f.natDegree ≤ 17) (ha : Red O (a*7) A)
    (hj : 18 ≤ j) (hj' : j < 49) :
    Red O (a * (shift (X^49*f)).coeff j) 0 := by
  obtain ⟨w,hw,he⟩ := binomial O
  have ht : shift (X^49:K[X]) = X^49 - 1 - 7 * shift w := by
    have ht := congrArg shift he
    rw [shift_pow,shift_line] at ht
    simp only [shift,add_comp,mul_comp,one_comp,ofNat_comp] at ht ⊢
    linear_combination -ht
  have hr := (shifted hw).mul (shifted hf)
  rw [show shift (0:Polynomial (ResidueField O)) = 0 by simp [shift],mul_zero] at hr
  have hr' := (ha.mul (hr.coeff j)).neg
  rw [coeff_zero,mul_zero,neg_zero] at hr'
  rw [shift_mul,ht,sub_mul,sub_mul,one_mul,coeff_sub,coeff_sub,coeff_X_pow_mul',
    ite_eq_right (by omega),coeff_eq_zero_of_natDegree_lt ((degree f).trans_lt (by omega)),
    mul_assoc,← map_ofNat C 7,coeff_C_mul]
  convert hr' using 1
  ring

theorem transfer (hf : RedPoly O f 0) (df : f.natDegree ≤ 66)
    (ha : Red O (a*7) A) (hg : RedPoly O g G) (he : Agree 49 (C a*f) g)
    (hh : Agree 49 H G) (dh : H.natDegree < 49) (hj : 18 ≤ j) (hj' : j < 49) :
    Red O (a*(shift f).coeff j) ((shift H).coeff j) := by
  let r := f %ₘ X^49
  let t := f /ₘ X^49
  have hx : (X:K[X])^49 ≠ 1 := by
    intro hx
    have ht := congrArg natDegree hx
    rw [natDegree_X_pow,natDegree_one] at ht
    contradiction
  have hd : r.natDegree < 49 := by
    simpa only [natDegree_X_pow] using natDegree_modByMonic_lt f (monic_X_pow 49) hx
  have ht : t.natDegree ≤ 17 := by
    rw [show t = _ from rfl,natDegree_divByMonic _ (monic_X_pow 49),natDegree_X_pow]
    omega
  have hd' : Agree 49 f r := ⟨t,sub_eq_iff_eq_add'.mpr (modByMonic_add_div f (X^49)).symm⟩
  have hr := inherit_red ((natDegree_C_mul_le a r).trans_lt hd) dh hg
    (((Agree.refl _).mul hd'.symm).trans he) hh
  have hv := ((shifted hr).coeff j).add (tail_shift (tail hf) ht ha hj hj')
  rw [add_zero,shift_mul,show shift (C a) = C a by simp [shift],coeff_C_mul,← mul_add,
    ← coeff_add,show shift r + shift (X^49*t) = shift f by
      rw [shift,shift,← add_comp,show r + X^49*t = f from modByMonic_add_div f (X^49)];rfl] at hv
  exact hv

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
