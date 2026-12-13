module

public import J2.Eleven.Reduction

/-! # The obstruction in characteristic zero -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K}
open IsLocalRing

theorem reflect_dilated {n : ℕ} (h : A.natDegree ≤ n) {d : K} (hd : d ≠ 0) :
    reflect n (Good.dilate d (reflect n A)) = C (d^n)*Good.dilate d⁻¹ A := by
  ext i
  rw [coeff_reflect,coeff_dilate,coeff_reflect,revAt_invol,coeff_C_mul,coeff_dilate]
  rcases le_or_gt i n with hi|hi
  · rw [revAt_le hi,inv_pow,mul_left_comm (d^n),pow_sub₀ d hd hi]
  · rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),zero_mul,zero_mul,mul_zero]

theorem reflect_unit (i : ℕ) :
    reflect i ((1+X:Polynomial K)^i) = (X+1)^i := by
  induction i with
  | zero => simp [reflect_one]
  | succ i ih =>
    rw [pow_succ,pow_succ,reflect_mul _ _ (F := i) (G := 1) (by simp [natDegree_pow]) (by simp),
      ih,reflect_add,reflect_one,reflect_one_X,pow_one]

theorem reflect_base (i j : ℕ) :
    reflect (i+j) ((1+X:Polynomial K)^j) = base i j := by
  have hj : ((1+X:Polynomial K)^j).natDegree ≤ j := by
    simp [natDegree_pow]
  conv_lhs => rw [← one_mul ((1+X:Polynomial K)^j),
    reflect_mul _ _ (F := i) (by simp) hj,reflect_one,reflect_unit]
  rfl

theorem obstruction [CharZero K] [IsAlgClosed K]
    (hc : Corner (reflect 9 A) g) (hA : A.natDegree ≤ 9)
    (hu : U.natDegree ≤ 13) (hr : r ≠ 0) (hs : r*t = s^2)
    (hd : (constraint A U r s t b).natDegree ≤ 12) : False := by
  obtain ⟨R,d,F,_,hR,hd',hf,_,he⟩ := hc.normalized
  obtain ⟨i,j,hij,h₉,hh⟩ : ∃ i j, (i = 2 ∨ i = 7) ∧ i+j = 9 ∧
      (reflect 9 F).map (residue R) = base i j := by
    rw [← reflect_map]
    rcases he with ⟨h,_⟩|⟨h,_⟩
    · exact ⟨7,2,Or.inr rfl,rfl,by rw [h]; exact reflect_base 7 2⟩
    · exact ⟨2,7,Or.inl rfl,rfl,by rw [h]; exact reflect_base 2 7⟩
  let e := d⁻¹
  apply descend R (reflect 9 F) hij h₉ hh (U := C (e^2)*Good.dilate e U)
    (r := r*e^2) (s := s*e) (t := t) (b := b*e)
  · exact (natDegree_C_mul_le ..).trans ((dilate_degree ..).trans hu)
  · exact mul_ne_zero hr (pow_ne_zero _ (inv_ne_zero hd'))
  · linear_combination e^2*hs
  · rw [← reflect_map,hf,reflect_dilated hA hd',constraint_scale]
    apply (natDegree_C_mul_le ..).trans
    change (constraint (Good.dilate e A) _ _ _ _ _).natDegree ≤ 12
    rw [constraint_dilate]
    exact (natDegree_C_mul_le ..).trans ((dilate_degree ..).trans hd)

end J2.Eleven
