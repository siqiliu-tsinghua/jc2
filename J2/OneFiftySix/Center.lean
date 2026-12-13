module

public import J2.OneFiftySix.Frame

/-! # Monic normalization and translation of the degree six coefficient -/

@[expose] public section
noncomputable section
namespace J2.OneFiftySix
open Polynomial Residue GD

variable {K : Type*} [Field K] {P Q : Plane K} {A B : Polynomial K}

structure Head (A B : Polynomial K) : Prop where
  ma : A.Monic
  mb : B.Monic
  da : A.natDegree = 6
  db : B.natDegree = 9
  centered : A.coeff 5 = 0
  jac : ∃ J : K, J ≠ 0 ∧ 2*A*derivative B-3*derivative A*B = C J

theorem unit_row (P : Plane K) (i : ℕ) :
    coeffX (dilate 1 1 (coeffX P i).leadingCoeff⁻¹ P) i = unitLeading (coeffX P i) := by
  ext j
  rw [coeffX_coeff,entry_dilate,unitLeading,coeff_mul_C,coeffX_coeff,one_pow,one_pow,
    one_mul,mul_one,mul_comm]

theorem center_next (ha : A.Monic) (hd : A.natDegree = 6) (t : K) :
    (A.comp (X+C t)).coeff 5 = A.coeff 5+6*t := by
  have he := A.as_sum_range_C_mul_X_pow
  have h₆ : A.coeff 6 = 1 := hd ▸ ha.coeff_natDegree
  rw [hd] at he
  conv_lhs => rw [he]
  norm_num [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_X_add_C_pow,
    h₆,Nat.choose,coeff_X]
  exact mul_comm _ _

theorem Frame.monic [CharZero K] (h : Frame P Q)
    (ha : (coeffX P 2).natDegree = 6) (hb : (coeffX Q 3).natDegree = 9) :
    ∃ U V : Plane K, Frame U V ∧ Head (coeffX U 2) (coeffX V 3) := by
  have hA : coeffX P 2 ≠ 0 := by intro he; rw [he,natDegree_zero] at ha; contradiction
  have hB : coeffX Q 3 ≠ 0 := by intro he; rw [he,natDegree_zero] at hb; contradiction
  let t := -(unitLeading (coeffX P 2)).coeff 5/6
  have hs := (h.scale one_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr hA))
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hB))).center t
  refine ⟨_,_,hs,?_,?_,?_,?_,?_,hs.top⟩
  all_goals rw [coeffX_center,unit_row]
  · exact (unit_monic hA).comp (monic_X_add_C _) (by simp)
  · exact (unit_monic hB).comp (monic_X_add_C _) (by simp)
  · rw [natDegree_comp,unit_degree hA,ha,natDegree_X_add_C]
  · rw [natDegree_comp,unit_degree hB,hb,natDegree_X_add_C]
  · rw [center_next (unit_monic hA) ((unit_degree hA).trans ha)]
    unfold t
    ring

end J2.OneFiftySix
