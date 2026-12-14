module

public import J2.TwoTwentyEight.Primitives
public import J2.Moment.Reflection

/-! # Reading the fifth cleared row at the reciprocal axis -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K} {N : Polynomial K}

omit [CharZero K] [IsAlgClosed K] in
theorem den_box : Box (den K) 0 14 := by
  refine ⟨?_,den_monic.bound⟩
  intro a ha
  rw [wt_axis]
  by_contra! hn
  apply MvPolynomial.mem_support_iff.mp ha
  have he : entry (den K) (a 0) (a 1) = 0 := by
    rw [den,← coeffX_coeff,coeffX_vertical,ite_eq_right (by omega),coeff_zero]
  rwa [entry,idx_eta] at he

omit [IsAlgClosed K] in
theorem Cleared.mark (t : Cleared P Q Z) (hp : Box P 8 32) (hq : Box Q 12 48)
    (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^17) :
    ∃ B, Mark (Moment.turn 8 32 P) B 8 (slice (Moment.turn 7 30 Z) 2) ∧
      Power (Moment.turn 8 32 P) B 32 48 1 := by
  have hz : Box Z 7 30 := ⟨t.xbound,t.ybound⟩
  have he := (read_three hp (den_box.mul hq) hz (by decide) rfl (h := 0) rfl
    (by rw [pow_zero,one_mul]; exact t.relation)).1
  rw [den_box.turn_mul hq] at he
  refine ⟨_,he,Moment.turn 12 48 Q,48,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,?_⟩
  have ht := hp.turn_eqn hq hj (j := 2) (by decide)
  refine ⟨MvPolynomial.C (-J)*y K^2,?_⟩
  change localJac 32 48 _ _ = x K^79 * _
  change localJac 32 48 _ _ = MvPolynomial.C (-J)*x K^79*y K^2 at ht
  rw [ht]; ring

theorem Twin.boxes (h : Twin P Q R f J) (hp : Bound (axis 0) P 8) :
    Box P 8 32 ∧ Box Q 12 48 := by
  have hz := h.leftRoot
  obtain ⟨guide,order⟩ := h.outer_orders (z := 0) (by decide) (by decide)
    (by decide) (by omega) (by omega)
  have hq : Bound (axis 0) Q 12 := guide.right (by decide) (by decide)
    order.vertex (by decide) hp h.table.monic.bound
  exact ⟨⟨hp,h.table.monic.bound⟩,hq,h.table.second.axis_of_level (by decide)⟩

theorem Cleared.degree (t : Cleared P Q Z) (h : Twin P Q R f J)
    (hp : Bound (axis 0) P 8) (hn : coeffX Z 5 = span K^4*N) :
    N.natDegree ≤ 1 ∨ N.natDegree = 2 ∧
      ∃ G, Light.Deep 4 32 (move G (Moment.turn 8 32 P)) := by
  obtain ⟨p,q⟩ := h.boxes hp
  obtain ⟨B,hb,hj⟩ := t.mark p q h.equation
  have ho := p.turn_top (by rw [h.table.monic.top]; simp)
  have hz : Box Z 7 30 := ⟨t.xbound,t.ybound⟩
  have hl : X^20 ∣ slice (Moment.turn 7 30 Z) 2 :=
    X_pow_dvd_iff.mpr fun i hi => hb.zero_unit (by decide) ho hj (by decide) (by omega)
  have he := hz.degree (i := 5) (by decide) hl
  by_cases hl' : N.natDegree ≤ 1
  · exact .inl hl'
  have hu := ne_zero_of_natDegree_gt (show 0 < N.natDegree by omega)
  have hd : (coeffX Z 5).natDegree = 8+N.natDegree := by
    rw [hn,natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hu,natDegree_pow,span_degree]
  have hw : (slice (Moment.turn 7 30 Z) 2).coeff 20 ≠ 0 := by
    rw [slice_coeff,hz.read (show 5+2=7 from rfl) (show 10+20=30 from rfl),
      ← coeffX_coeff,← show (coeffX Z 5).natDegree = 10 by omega]
    exact coeff_natDegree.trans_ne (leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt (show 0 < (coeffX Z 5).natDegree by omega)))
  obtain ⟨G,_,hG⟩ := hb.locate (by decide) ho hj (by decide) hw (by decide)
    (by decide : 0 < 4) (by decide)
  exact .inr ⟨by omega,G,hG⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Rows.variance (r : Rows P M D E) (hm : Mother f M)
    (hf : border P = f^2) (hp : Box P 8 32)
    {a : ℕ} {G : Polynomial K} (hw : Light.Deep a (8*a) (move G (Moment.turn 8 32 P))) :
    (16*E-7*D^2).natDegree ≤ 12-2*a := by
  have hv := hp.variance (by decide) hw
  rw [hf,hm.factor,r.first,r.second] at hv
  have he : (16:Polynomial K)*(span K^7*M)^2*(span K^10*E)-
      7*(span K^12*M*D)^2 = span K^24*M^2*(16*E-7*D^2) := by ring
  norm_num only [Nat.cast_ofNat] at hv
  rw [he] at hv
  by_cases hz : 16*E-7*D^2 = 0
  · simp [hz]
  have h₀ := pow_ne_zero 24 (show span K ≠ 0 from span_monic.ne_zero)
  have h₁ := pow_ne_zero 2 hm.monic.ne_zero
  rw [natDegree_mul (mul_ne_zero h₀ h₁) hz,natDegree_mul h₀ h₁,natDegree_pow,
    natDegree_pow,span_degree,hm.degree] at hv
  omega

end J2.TwoTwentyEight
