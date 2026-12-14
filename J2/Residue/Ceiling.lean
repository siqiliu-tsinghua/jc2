module

public import J2.Residue.Single

/-! # Strict decay at a nonintegral horizontal aspect ratio -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {P Q R T : Plane K} {m b k r s : ℕ}
namespace Residue
variable {A : Polynomial K}

theorem Fraction.infinity_strict [CharZero K] [IsAlgClosed K] (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : A ≠ 0) (ht : slice P m ≠ 0)
    (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hb : Bound (dir 1 b) P ((slice P m).natDegree+(m:ℤ)*b))
    (hk : 0 < k) (hd : k*m < (slice P m).natDegree) :
    (slice R (m-1)).natDegree + k < (A*slice P m).natDegree := by
  have hl := (Nat.le_mul_of_pos_left m hk).trans hd.le
  have ht' := h.estimate hp hm hb (by decide) (j := (slice P m).natDegree) (by ring)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
    (along_degree le_rfl b) (i := (slice R (m-1)).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr)
    (jac_source hj) (by decide) (by simp; positivity)
    (by simp; rw [add_mul,one_mul,mul_comm (b:ℤ)]; omega)
  norm_num at ht'
  rw [natDegree_mul ha ht]
  by_contra! hn
  have hv : ((slice P m).natDegree:ℤ)+A.natDegree-(slice R (m-1)).natDegree ≤ k := by omega
  have h₁ := mul_le_mul_of_nonneg_right hv (Int.natCast_nonneg m)
  have h₂ : (k:ℤ)*m < (slice P m).natDegree := by exact_mod_cast hd
  have : (0:ℤ) < 0 := by linear_combination ht' + h₁ + h₂
  omega

end Residue

namespace Horizontal
open Residue
variable [CharZero K] [IsAlgClosed K] {A : ℕ} {B : Polynomial K}

theorem ceiling (h : Horizontal P Q T r s A b) (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0)
    (hn : slice R (r*b-1) ≠ 0) (hk : 0 < k) (hb : k*b < A) :
    (slice R (r*b-1)).natDegree + k < (B*slice P (r*b)).natDegree := by
  obtain ⟨hp,hd,_⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  apply hr.infinity_strict (h.minimal.horizontal h.left).bound hm ha hp hn h.minimal.keller (b := 1)
    _ hk
  · rw [hd,mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hb h.data.left_pos
  intro i hi
  have hh := degree_mem hi
  rw [degree_pair,h.data.left,mul_add] at hh
  rw [hd,wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
  omega

theorem single_strict (h : Horizontal P Q T r s A b)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ b)
    (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0) (hn : slice R (r*b-1) ≠ 0)
    (hk : (B*slice P (r*b)).rootMultiplicity 0 ≤ (slice R (r*b-1)).rootMultiplicity 0+k)
    (hp : 0 < k) (hb : k*b < A) : False :=
  (h.ceiling hr ha hn hp hb).not_ge (h.single_pole hs hr ha hn hk)

end Horizontal

end J2
