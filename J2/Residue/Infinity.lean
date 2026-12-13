module

public import J2.Residue.Denominator

/-! # A degree bound before clearing the finite poles -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {A : Polynomial K} {b m k : ℕ}

theorem jac_source (hj : Keller P Q) : Source P Q 0 0 (-1) := by
  obtain ⟨J,_,he⟩ := hj
  refine ⟨-J,?_⟩
  simp only [localJac,radial,Int.cast_zero,Nat.cast_zero,zero_mul,zero_add,map_neg]
  norm_num
  rw [← he,jac]
  ring

theorem Fraction.infinity [CharZero K] [IsAlgClosed K] (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : A ≠ 0) (ht : slice P m ≠ 0)
    (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hb : Bound (dir 1 b) P ((slice P m).natDegree+(m:ℤ)*b))
    (hk : 0 < k) (hd : k*m ≤ (slice P m).natDegree) :
    (slice R (m-1)).natDegree + k ≤ (A*slice P m).natDegree := by
  have hl := (Nat.le_mul_of_pos_left m hk).trans hd
  have ht' := h.estimate hp hm hb (by decide) (j := (slice P m).natDegree) (by ring)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
    (along_degree le_rfl b) (i := (slice R (m-1)).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr)
    (jac_source hj) (by decide) (by simp; positivity)
    (by simp; rw [add_mul,one_mul,mul_comm (b:ℤ)]; omega)
  norm_num at ht'
  rw [natDegree_mul ha ht]
  by_contra! hn
  have hv : ((slice P m).natDegree:ℤ)+A.natDegree-(slice R (m-1)).natDegree < k := by omega
  have h₁ := mul_lt_mul_of_pos_right hv (Int.natCast_pos.mpr hm)
  have h₂ : (k:ℤ)*m ≤ (slice P m).natDegree := by exact_mod_cast hd
  have : (0:ℤ) < 0 := by linear_combination ht' + h₁ + h₂
  omega

end J2.Residue
