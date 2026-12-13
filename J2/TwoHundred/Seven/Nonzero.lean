module

public import J2.TwoHundred.Seven.Rows
public import J2.Check.Local

/-! # The diagonal cubic cannot vanish at the origin -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {J a : K}
  {f g : Polynomial K} {E M k : ℕ}

theorem radial_zero (hp : Bound (dir 1 1) P M) (hl : Bound (inward 5 1) P (-(E:ℤ)))
    (hm : M = 3*E) (hk : 0 < k)
    (hu : Bound (inward 2 k) (center 0 (reverse M P)) (-(2*↑(E*k:ℕ)))) :
    slice (radial E P) 0 = 0 := by
  simp only [center,map_zero,add_zero,subst_id] at hu
  ext i
  rw [slice_coeff,Check.entry_radial,coeff_zero,Int.cast_natCast]
  by_cases hn : entry P i 0 = 0
  · rw [hn,mul_zero]
  have hv : idx i 0 ∈ P.support := MvPolynomial.mem_support_iff.mpr hn
  have h₀ := hl _ hv
  have h₁ := hp _ hv
  simp only [wt_inward,wt_dir,idx_left,idx_right,Nat.cast_zero,mul_zero,mul_one,
    add_zero,neg_le_neg_iff] at h₀ h₁
  have hr : entry (reverse M P) (M-i) 0 = entry P i 0 :=
    hp.reindex_entry (by simp; omega)
  have h₂ := hu _ (MvPolynomial.mem_support_iff.mpr (hr.trans_ne hn))
  rw [wt_inward,idx_left,idx_right,Nat.cast_zero,mul_zero,add_zero,neg_le_neg_iff] at h₂
  have he : 2*E*k ≤ k*(M-i) := by rw [mul_assoc]; exact_mod_cast h₂
  rw [mul_comm k] at he
  have := Nat.le_of_mul_le_mul_right he hk
  rw [show i = E by omega,sub_self,zero_mul]

theorem Sheet.nonzero [CharZero K] [IsAlgClosed K] (h : Sheet P Q R f g a J) :
    g.eval 0 ≠ 0 := by
  intro hz
  have hk := (rootMultiplicity_pos h.gm.ne_zero).mpr (show g.IsRoot 0 from hz)
  have hl : slice (radial 15 P) 0 = 0 :=
    radial_zero (M := 45) (E := 15) h.hp.bound h.leftBound rfl hk (h.at_left hk)
  have hr : slice (radial 20 Q) 0 = 0 :=
    radial_zero (M := 60) (E := 20) h.hq.bound h.rightBound rfl hk (h.at_right hk)
  have hj := congrArg (fun T => slice T 0)
    (show localJac 15 20 P Q = MvPolynomial.C J*x K^32 from h.equation)
  simp only [localJac,slice_sub,slice_mul,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
    tsub_zero,hl,hr,zero_mul,mul_zero,sub_zero] at hj
  have hh : slice (MvPolynomial.C J*x K^32) 0 ≠ 0 := by
    rw [slice_scale,slice_x_pow,ite_eq_left rfl]
    exact mul_ne_zero (C_ne_zero.mpr h.jn) (pow_ne_zero _ X_ne_zero)
  apply hh
  rw [slice_mul,Finset.range_one,Finset.sum_singleton,tsub_zero]
  exact hj.symm

end J2.TwoHundred.Seven
