module

public import J2.Direct.Unpad
public import J2.Triple.Normalize

/-! # Normalizing the small pair without losing the nonzero source -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Direct
open Triple (offset_zero)

variable {K : Type*} [Field K] {P Q W : Plane K} {J μ : K} {i j k : ℕ}

theorem outside {m : ℕ} (h : Bound (dir k 1) P (m:ℤ)) (hi : m < k*i+j) : entry P i j = 0 := by
  by_contra hn
  have ht := h _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_one,mul_comm,← Nat.cast_mul,← Nat.cast_add] at ht
  omega

theorem Small.left_zero (h : Small k P Q W J μ) (hi : 3*k+1 < k*i+j ∨ 3+j ≤ i) : entry P i j = 0 :=
  hi.elim (outside h.dp) h.p.out

theorem Small.right_zero (h : Small k P Q W J μ) (hi : 2*k+1 < k*i+j ∨ 2+j ≤ i) : entry Q i j = 0 :=
  hi.elim (outside h.dq) h.q.out

theorem Small.product (h : Small k P Q W J μ) : entry P 3 1 * entry Q 2 1 = J := by
  have ht := congrArg (fun F => entry F 4 1) h.source
  norm_num [entry_jac,Finset.sum_range_succ,entry_scale,entry_add,entry_xy_one] at ht
  have := h.kp
  simp (disch := omega) only [h.left_zero,h.right_zero,offset_zero h.offset] at ht
  linear_combination ht

/-- Variables on the right hand side are kept in the same polynomial W. -/
structure System (k : ℕ) (P Q W : Plane K) (μ : K) : Prop where
  offset : Offset W 3
  constant : entry W 0 0 ≠ 0
  equation : jac P Q = x K^4*y K + W
  left_zero : ∀ {i j : ℕ}, 3*k+1 < k*i+j ∨ 3+j ≤ i → entry P i j = 0
  right_zero : ∀ {i j : ℕ}, 2*k+1 < k*i+j ∨ 2+j ≤ i → entry Q i j = 0
  p31 : entry P 3 1 = 1
  p20 : entry P 2 0 = μ
  p21 : entry P 2 1 = 0
  q21 : entry Q 2 1 = 1
  q10 : entry Q 1 0 = μ
  corner : entry Q 0 (2*k+1) ≠ 0

theorem Small.normalize (h : Small k P Q W J μ) :
    ∃ U V : Plane K, System k U V W μ := by
  have := h.kp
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
  · rw [hu,h.right_zero (by omega),mul_zero,sub_zero,inv_mul_cancel₀ ha]
  · rw [hu,h.right_zero (by omega),mul_zero,sub_zero,h.p.next (by decide),
      ← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  · rw [hu,hc,sub_self,mul_zero]
  · rw [hv,inv_mul_cancel₀ hb]
  · rw [hv,h.q.next (by decide),← mul_assoc,inv_mul_cancel₀ hb,one_mul]
  · rw [hv]
    exact mul_ne_zero (inv_ne_zero hb) (mem_support_iff.mp h.corner)

end J2.Direct
