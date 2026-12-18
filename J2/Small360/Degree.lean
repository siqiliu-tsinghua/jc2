module

public import J2.Small360.Ray

/-! # Transport of degrees to an endpoint by the Jacobian identity -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem split_degree (h : Layer a b E P A p) (hp : 0 < A)
    (hd : 0 < p.natDegree) (hm : ∀ z : K, p.rootMultiplicity z ≠ p.natDegree)
    (hb : 0 < b) (hc : 0 < d)
    (k : Layer a b F Q B q) (w : Layer a b (E+F) (localJac E F P Q) (L+a+d) j)
    (hr : RowRel A L p j) : A*q.natDegree = B*p.natDegree := by
  have hf := h.ne hb
  have hg := k.ne hb
  have hj := w.ne hb
  have ht := w.top.le (h.jac_bound k)
  rcases (show L+a+d ≤ A+B+a by omega).eq_or_lt with hL|hL
  · have he := h.bracket k
    rw [← hL,w.row,← map_intCast (Polynomial.C : K →+* K[X])] at he
    rw [show L = A+B-d by omega] at hr
    obtain ⟨S,hS,hw⟩ := clock_of_stop hf hg hj hp hc (Int.cast_ne_zero.mpr hb.ne') hr he
    have hhigh : 1 < S.natDegree := by
      by_contra! hle
      obtain ⟨z,hz⟩ := hw.linear_root hd hle
      exact hm z hz
    have hd' := congrArg Polynomial.natDegree hS
    rw [natDegree_mul hf hg,natDegree_mul hj hw.nonzero] at hd'
    have he₁ : (p.natDegree:ℤ)+q.natDegree = j.natDegree + (S.natDegree:ℤ) := by omega
    have he₂ := congrArg (Nat.cast : ℕ → ℤ) (hw.degree hd hhigh)
    rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg hp.le] at he₂
    linear_combination A*he₁ + hr.degrees hp hf hj hd - he₂
  · exact (h.rel k w hL).degrees hp hf hg hd

namespace Ray
variable (h : Ray P E c f)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem up (t : Layer 0 1 F Q B g)
    (k : Layer h.a h.b F (h.pull Q) H q)
    (dg : h.A*q.natDegree = H*h.p.natDegree) : E*H ≤ h.A*B := by
  obtain ⟨m,hm,he,hq⟩ := k.top.faceCol_term (neg_ne_zero.mpr h.bp.ne')
  rw [faceCol,k.row] at hq
  have hu := (translate t h.shift).top.bound _ hm
  rw [wt_inward,hq] at he hu
  have hb := h.bp
  have h₀ : H+h.a*q.natDegree ≤ h.b*B := by
    linear_combination h.b*hu - he
  apply le_of_mul_le_mul_left _ h.bp
  have hp := h.pos
  linear_combination h.A*h₀ - H*h.height - h.a*dg

omit [CharZero K] [IsAlgClosed K] in
theorem fdeg : 0 < f.natDegree := by
  have ht := order_le_degree f h.z
  rw [h.order] at ht
  exact h.degree.trans_le ht

omit [IsAlgClosed K] in
theorem down (t : Layer 0 1 F Q B g)
    (k : Layer h.a h.b F (h.pull Q) H q)
    (r : RowRel E B f g) (hf : f ≠ 0) : h.A*B ≤ E*H := by
  have ht := ((translate t h.shift).turn k (by decide) h.bp (by simpa using h.ap)).1
  rw [order_comp (t.ne (by decide)) (by simp)] at ht
  simp only [eval_add,eval_X,eval_C,zero_add,one_mul,zero_mul,sub_zero] at ht
  have hr := r.orders h.ep hf (t.ne (by decide)) h.fdeg h.z
  rw [h.order] at hr
  have hp := h.ep
  linear_combination E*ht + B*h.height + h.a*hr

end Ray

end J2.Small360
