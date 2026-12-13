module

public import J2.Degree26

/-! # The integer vertices on a mixed face -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {r s p q M B g : ℕ} {u v a : ℤ}

theorem Top.neg_axis_zero_nat (h : Top (-axis 0) P a) :
    ∃ p : ℕ, a = -(p:ℤ) := by
  obtain ⟨m,_,he⟩ := h.realized
  exact ⟨m 0,by simpa using he.symm⟩

theorem mixed_left_mem (h : IsWeightedHomogeneous (mixed u v) P a)
    (hu : 0 < u) (hp : Top (-axis 0) P (-(p:ℤ)))
    (he : u*q-v*p = a) : idx p q ∈ P.support := by
  obtain ⟨m,hm,he'⟩ := hp.realized
  have hh := wt_eq_of_mem h hm
  rw [wt_neg,wt_axis] at he'
  have hx : m 0 = p := by omega
  rw [wt_mixed,hx] at hh
  have hy := mul_left_cancel₀ hu.ne' (sub_left_inj.mp (hh.trans he.symm))
  rw [← hx,← (show m 1 = q by omega),idx_eta]
  exact hm

theorem mixed_right_mem (h : IsWeightedHomogeneous (mixed u v) P a)
    (hv : 0 < v) (hp : Top (axis 1) P q)
    (he : u*q-v*p = a) : idx p q ∈ P.support := by
  obtain ⟨m,hm,he'⟩ := hp.realized
  have hh := wt_eq_of_mem h hm
  rw [wt_axis] at he'
  have hy : m 1 = q := by omega
  rw [wt_mixed,hy] at hh
  have hx := mul_left_cancel₀ hv.ne' (sub_right_inj.mp (hh.trans he.symm))
  rw [← hy,← (show m 0 = p by omega),idx_eta]
  exact hm

theorem mixed_extreme_x (hu : 0 < u) (hv : 0 < v)
    (h : IsWeightedHomogeneous (mixed u v) P (u*B-v*M)) (ht : Top (axis 1) P B) :
    Top (axis 0) P M := by
  apply top_of_mem _ (mixed_right_mem h hv ht rfl) (by simp)
  intro m hm
  have hh := wt_eq_of_mem h hm
  have hb := ht.bound m hm
  rw [wt_axis] at hb ⊢
  rw [wt_mixed] at hh
  have := mul_le_mul_of_nonneg_left hb hu.le
  apply le_of_mul_le_mul_left _ hv
  omega

theorem mixed_narrow (hu : 0 < u) (hv : 0 < v)
    (h : IsWeightedHomogeneous (mixed u v) P (u*B-v*M))
    (ht : Top (axis 1) P B) (hb : Bound (-axis 0) P (-(M:ℤ))) : MonoAt P M B := by
  have hx := mixed_extreme_x hu hv h ht
  apply monoAt_of_unique ht.nonzero
  intro m hm
  have h₁ := hx.bound m hm
  have h₂ := hb m hm
  rw [wt_axis] at h₁
  rw [wt_neg,wt_axis] at h₂
  have he : m 0 = M := by omega
  have hh := wt_eq_of_mem h hm
  rw [wt_mixed,he] at hh
  have hy := mul_left_cancel₀ hu.ne' (sub_left_inj.mp hh)
  exact exp_ext (by rw [idx_left,he]) (by rw [idx_right]; omega)

/-- The extreme points of a homogeneous common base are integer points. -/
theorem Rising.mother [CharZero K] (h : Rising P r M B u v) (hk : MinBad P Q)
    (data : DegreeData P.totalDegree Q.totalDegree g r s) :
    ∃ (H : Plane K) (c d : K), H ≠ 0 ∧ IsWeightedHomogeneous (mixed u v) H (u*B-v*M) ∧
      Top (axis 1) H B ∧ Top (axis 0) H M ∧ c ≠ 0 ∧ d ≠ 0 ∧
      face (mixed u v) (r*(u*B-v*M)) P = C c * H^r ∧
      Top (mixed u v) Q (s*(u*B-v*M)) ∧
      face (mixed u v) (s*(u*B-v*M)) Q = C d * H^s := by
  have hi : 0 < mixed u v 1 := by rw [mixed_one]; exact h.up
  have hr : (r:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr data.left_pos.ne'
  obtain ⟨t,_,hp,hq,hc⟩ := hk.common data hi
  have he := mul_left_cancel₀ hr (hp.unique h.top)
  rw [he] at hq hc
  obtain ⟨H,c,d,hn,hw,hc,hd',he,hf⟩ := hc
  obtain ⟨a,ha⟩ := top_exists (axis 1) hn
  have ht := h.height
  rw [he,Nat.cast_mul] at ht
  have hh := mul_left_cancel₀ hr ((((ha.pow r).C_mul hc).unique ht))
  subst a
  exact ⟨H,c,d,hn,hw,ha,mixed_extreme_x h.up h.vp hw ha,hc,hd',he,hq,hf⟩

theorem Rising.lower [CharZero K] (h : Rising P r M B u v) (hk : MinBad P Q)
    (data : DegreeData P.totalDegree Q.totalDegree g r s) :
    ∃ p q : ℕ, p < M ∧ q < B ∧ u*q-v*p = u*B-v*M ∧
      Top (-axis 0) (face (mixed u v) (r*(u*B-v*M)) P) (-(↑(r*p : ℕ))) := by
  obtain ⟨H,c,d,hn,hw,ht,_,hc,_,he,_⟩ := h.mother hk data
  obtain ⟨a,ha⟩ := top_exists (-axis 0) hn
  obtain ⟨p,rfl⟩ := ha.neg_axis_zero_nat
  obtain ⟨m,hm,hx⟩ := ha.realized
  rw [wt_neg,wt_axis] at hx
  have hh := wt_eq_of_mem hw hm
  rw [wt_mixed,show m 0 = p by omega] at hh
  have hp : p < M := by
    by_contra! hle
    have hm' := mixed_narrow h.up h.vp hw ht (ha.bound.mono (by omega))
    apply h.wide.not_mono (i := r*M) (j := r*B)
    rw [he]
    exact (hm'.pow r).C_mul hc
  refine ⟨p,m 1,hp,?_,hh,?_⟩
  · have := mul_lt_mul_of_pos_left (show (p:ℤ) < M by omega) h.vp
    have hh' : (m 1:ℤ) < B := lt_of_mul_lt_mul_left (by omega) h.up.le
    omega
  · rw [he,Nat.cast_mul,← mul_neg]
    exact (ha.pow r).C_mul hc

end J2
