module

public import J2.Triple.Small
public import J2.Coefficients.Plane

/-! # Normalizing the small pair without losing the nonzero source -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple

variable {K : Type*} [Field K] {P Q W : Plane K} {J μ : K} {i j k : ℕ}

theorem Cap.out (h : Cap P k μ) (h₁ : k+j ≤ i) : entry P i j = 0 := by
  by_contra hn
  have ht := h.bound _ (mem_support_iff.mpr hn)
  rw [delta,wt_dir,idx_left,idx_right] at ht
  omega

theorem Cap.next (h : Cap P k μ) (hk : 1 ≤ k) :
    entry P (k-1) 0 = entry P k 1 * μ := by
  obtain ⟨a,ha⟩ := h.shape
  have h₁ : wt delta (idx (k-1) 0) = (k:ℤ)-1 := by simp [delta,wt_pair]; omega
  have h₂ : wt delta (idx k 1) = (k:ℤ)-1 := by simp [delta,wt_pair]; ring
  rw [← entry_face h₁,← entry_face h₂,ha]
  simp [entry_scale,entry_add,entry_xy_one,entry_x]

theorem Small.left_zero (h : Small P Q W J μ) (hi : 4 < i+j ∨ 3+j ≤ i) : entry P i j = 0 :=
  hi.elim (entry_zero (k := 4) h.dp) h.p.out

theorem Small.right_zero (h : Small P Q W J μ) (hi : 3 < i+j ∨ 2+j ≤ i) : entry Q i j = 0 :=
  hi.elim (entry_zero (k := 3) h.dq) h.q.out

theorem offset_zero (h : Offset W 3) (hi : 0 < j ∨ 3 < i) : entry W i j = 0 := by
  by_contra hn
  have ht := h.exponents (mem_support_iff.mpr hn)
  rw [idx_left,idx_right] at ht
  omega

theorem Small.product (h : Small P Q W J μ) : entry P 3 1 * entry Q 2 1 = J := by
  have ht := congrArg (fun F => entry F 4 1) h.source
  norm_num [entry_jac,Finset.sum_range_succ,entry_scale,entry_add,entry_xy_one] at ht
  simp (disch := decide) only [h.left_zero,h.right_zero,offset_zero h.offset] at ht
  linear_combination ht

/-- Variables on the right hand side are kept in the same polynomial W. -/
structure System (P Q W : Plane K) (μ : K) : Prop where
  offset : Offset W 3
  constant : entry W 0 0 ≠ 0
  equation : jac P Q = x K^4*y K + W
  left_zero : ∀ {i j : ℕ}, 4 < i+j ∨ 3+j ≤ i → entry P i j = 0
  right_zero : ∀ {i j : ℕ}, 3 < i+j ∨ 2+j ≤ i → entry Q i j = 0
  p31 : entry P 3 1 = 1
  p20 : entry P 2 0 = μ
  p21 : entry P 2 1 = 0
  q21 : entry Q 2 1 = 1
  q10 : entry Q 1 0 = μ
  cubic : entry Q 0 3 ≠ 0

theorem Small.normalize (h : Small P Q W J μ) :
    ∃ U V : Plane K, System U V W μ := by
  let a := entry P 3 1
  let b := entry Q 2 1
  let c := entry P 2 1 / b
  have he : a*b = J := h.product
  have hn : a*b ≠ 0 := he.symm ▸ h.jn
  have ha := left_ne_zero_of_mul hn
  have hb := right_ne_zero_of_mul hn
  let U := C a⁻¹ * (P-C c*Q)
  let V := C b⁻¹ * Q
  have hu (i j : ℕ) : entry U i j = a⁻¹*(entry P i j-c*entry Q i j) := by
    rw [show U = _ from rfl,entry_scale,entry_sub,entry_scale]
  have hv (i j : ℕ) : entry V i j = b⁻¹*entry Q i j := entry_scale _ _ _ _
  have hc : c*b = entry P 2 1 := div_mul_cancel₀ _ hb
  refine ⟨U,V,h.offset,h.constant,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h₁ : a⁻¹*b⁻¹*J = 1 := by rw [← he]; field_simp
    unfold U V
    rw [jac_C_mul_left,jac_C_mul_right,jac_sub_left,jac_C_mul_left,jac_self,
      mul_zero,sub_zero,h.source,← mul_assoc,← mul_assoc,← map_mul,← map_mul,h₁,map_one,one_mul]
  · intro i j hij
    rw [hu,h.left_zero hij,h.right_zero (by omega)]
    ring
  · intro i j hij
    rw [hv,h.right_zero hij,mul_zero]
  · rw [hu,h.right_zero (by decide),mul_zero,sub_zero,inv_mul_cancel₀ ha]
  · rw [hu,h.right_zero (by decide),mul_zero,sub_zero,h.p.next (by decide),
      ← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  · rw [hu,hc,sub_self,mul_zero]
  · rw [hv,inv_mul_cancel₀ hb]
  · rw [hv,h.q.next (by decide),← mul_assoc,inv_mul_cancel₀ hb,one_mul]
  · rw [hv]
    exact mul_ne_zero (inv_ne_zero hb) (mem_support_iff.mp h.cubic)

end J2.Triple
