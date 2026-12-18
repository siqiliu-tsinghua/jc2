module

public import J2.Integral364.Primitive

/-! # Integrality of the normalized power difference at nineteen -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem at_top [CharP K 19] (ha : A.natDegree = 9) (he : E ≠ 0)
    (hh : E.natDegree ≤ 16) : 4*derivative A*E-A*derivative E ≠ 0 := by
  intro hw
  have hθ : theta 4 1 A E = 0 := by
    norm_num [theta_eq]
    linear_combination hw
  have ht := theta_top 4 1 A E
  rw [hθ,coeff_zero] at ht
  have hn := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right
    (leadingCoeff_ne_zero.mpr he))).resolve_right (leadingCoeff_ne_zero.mpr hn)
  have hv : ((4*A.natDegree:ℕ):K) = E.natDegree := by
    rw [Nat.cast_mul]
    simpa using sub_eq_zero.mp hz
  have hs := (CharP.natCast_eq_natCast K 19).mp hv
  unfold Nat.ModEq at hs
  omega

theorem Primitive.integral [IsAlgClosed K] [CharP (ResidueField R) 19]
    (h : Primitive A B E) (ha : RedPoly R A F) (hf : F.natDegree = 9)
    (hb : RedPoly R B G) (hg : G ≠ 0) (hh : E.natDegree ≤ 16) :
    ∃ M, RedPoly R E M := by
  have hb' : B ≠ 0 := fun e => hg ((hb.eq (Red.zero R).const (by rw [e,map_zero])).trans (map_zero _))
  obtain ⟨v,M,hv,hm,hm'⟩ := RedPoly.primitive R (h.nonzero hb')
  have he := ((((RedPoly.ofNat R 4).mul ha.deriv).mul hm).sub (ha.mul hm.deriv))
  obtain ⟨w,hw,he'⟩ := (hb.pow 2).proportional he (pow_ne_zero 2 hg) (v := v) (by
    rw [derivative_C_mul]
    linear_combination C v*h.first)
  have hn : w ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul] at he'
    exact at_top hf hm' (hm.degree ((natDegree_C_mul_le ..).trans hh)) he'
  have ht := (hw.inv hn).const.mul hm
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hv,map_one,one_mul] at ht
  exact ⟨_,ht⟩

theorem Primitive.reduced (h : Primitive A B E)
    (ha : RedPoly R A F) (hb : RedPoly R B G) (he : RedPoly R E H) : Primitive F G H where
  first := ((((RedPoly.ofNat R 4).mul ha.deriv).mul he).sub (ha.mul he.deriv)).eq (hb.pow 2) h.first
  second := ((((RedPoly.ofNat R 3).mul hb.deriv).mul he).sub (hb.mul he.deriv)).eq (ha.pow 3) h.second

end J2.Integral364
