module

public import J2.Moment.Unit
public import J2.Moment.Free
public import J2.Moment.Estimate

/-! # Turning a short quotient back into a polynomial moment -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q B R Z : Plane K} {J : K} {u : Polynomial K}
    {m M n N k j e i t d l : ℕ}

theorem Box.turn_twice (hp : Box P m M) :
    turn M m (turn m M P) = P := by
  rw [P.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h₁ := hp.left _ hd
  have h₂ := hp.right _ hd
  rw [wt_axis] at h₁ h₂
  rw [turn_monomial,turn_monomial,idx_left,idx_right,Nat.sub_sub_self (by omega),
    Nat.sub_sub_self (by omega),idx_eta]

theorem Box.turn_shift (h : Box Q n N) (k : ℕ) :
    turn (k+n) N Q = y K^k*turn n N Q := by
  rw [Q.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hx := h.left _ ha
  rw [wt_axis] at hx
  rw [turn_monomial,turn_monomial,monomial_pair,monomial_pair,idx_left,idx_right,
    idx_left,idx_right,Nat.add_sub_assoc (by omega : a 0 ≤ n),pow_add]
  ring

theorem Box.mark (hp : Box P m M) (hq : Box Q n N) (hz : Box Z l d)
    (hi : M+l = (j+1)+N) (hd : m+d = n) (hm : 0 < M)
    (he : x K^(l+1) ∣ turn n N Q-turn m M P*Z) :
    Mark P (y K^j*Q) M (slice (turn l d Z) 0) := by
  have hl := turn_low he (show M+l+1 = l+1+M by omega) hm (m+d)
  rw [map_sub,(turn_bound m M P).turn_mul hz,hp.turn_twice,hd,hi,
    (turn_bound n N Q).turn_shift,
    hq.turn_twice,pow_succ',mul_assoc] at hl
  obtain ⟨L,hL,hv,_⟩ := extract hp.right hm hl
  exact ⟨hp.right,L,hL,hv⟩

theorem Model.clear_ratio [CharZero K] [IsAlgClosed K] (h : Model P B u m t)
    (hm : 0 < m) (hq : Bound (axis 1) Q n) (hpow : Ratio P Q M N 1)
    (hs : m ≤ M) (hl : l+2*M < t) (hw : ((M:ℤ)+l-N)*m < M) (hd : m+d = n) :
    ∃ Z, Box Z l d ∧ x K^(l+1) ∣ Q-P*Z := by
  have hh : Quiet B (along u*Q) m (l+1) := by
    intro L T hr r hi
    rw [mul_left_comm L] at hr ⊢
    by_contra hn
    have h₁ := h.piece hr
    obtain ⟨z,k,U,V,hk,hkm,_,h₂,hu,hv⟩ := h₁.pole hm (by omega : r < t) hn
    have ht := Ratio.weight h₂ hk hu (by omega) hv ((hpow.multiply L).centered z) (by omega)
    apply (shrink_weight hw hk hkm).not_ge
    exact ht.trans (mul_le_mul_of_nonneg_right (by omega) (by omega))
  obtain ⟨T,hT,hx,he⟩ := h.clear hm (by omega : l+1 ≤ t) hq hh
  exact ⟨T,⟨hx.mono (by omega),hT.mono (by omega)⟩,he⟩

theorem Model.clear_power [CharZero K] [IsAlgClosed K] (h : Model P B u m t)
    (hm : 0 < m) (hq : Bound (axis 1) Q n) (hpow : Power P Q M N 1)
    (hs : m ≤ M) (hl : l+2*M < t) (hw : ((M:ℤ)+l-N)*m < M) (hd : m+d = n) :
    ∃ Z, Box Z l d ∧ x K^(l+1) ∣ Q-P*Z :=
  h.clear_ratio hm hq hpow.as_ratio hs hl hw hd

variable [CharZero K] [IsAlgClosed K]

/-- For (j+1)m < M the j-th moment has no finite poles, and degree at most
n-m. The leading coefficient of P in Y can have the full X-degree m. -/
theorem Box.ratio_moment (hp : Box P m M) (hq : Box Q n N)
    (hs : (slice P M).eval 0 = 1) (hm : 0 < m) (hd : m+d = n)
    (hf : M ≤ j+1+N) (hw : (j+1)*m < M)
    (hj : Ratio (turn m M P) (turn n N Q) M N 1) :
    ∃ W, Mark P (y K^j*Q) M W ∧ W.natDegree ≤ d := by
  let l := j+1+N-M
  have hi : M+l = j+1+N := Nat.add_sub_of_le hf
  have hc : ((M:ℤ)+l-N)*m < M := by
    rw [← Nat.cast_add,hi,Nat.cast_add,add_sub_cancel_right,← Nat.cast_mul]
    exact_mod_cast hw
  have hb := (Nat.le_mul_of_pos_left m (Nat.succ_pos j)).trans hw.le
  obtain ⟨B,u,h⟩ := model (turn_bound m M P).right (hp.turn_top hs) (l+2*M+1)
  obtain ⟨Z,hz,he⟩ := h.clear_ratio hm (turn_bound n N Q).right hj hb
    (by omega : l+2*M < _) hc hd
  exact ⟨_,hp.mark hq hz hi hd (by omega) he,
    (turn_bound l d Z).left.slice_degree (by simp)⟩

theorem Box.moment (hp : Box P m M) (hq : Box Q n N)
    (hs : (slice P M).eval 0 = 1) (hm : 0 < m) (hd : m+d = n)
    (hf : M ≤ j+1+N) (hw : (j+1)*m < M)
    (hj : Power (turn m M P) (turn n N Q) M N 1) :
    ∃ W, Mark P (y K^j*Q) M W ∧ W.natDegree ≤ d :=
  hp.ratio_moment hq hs hm hd hf hw hj.as_ratio

theorem Box.cutoff (hp : Box P m M) (hq : Box Q n N)
    (hs : (slice P M).eval 0 = 1) (hm : 0 < m) (hd : m+d = n)
    (hf : M ≤ j+1+N) (hw : (j+1)*m < M)
    (hj : localJac m n P Q = C J*x K^e) (hc : (m:ℤ)+n-e = k+1)
    (hi : d < i) (ht : i < t) :
    ∃ B R, Piece P (y K^j*Q) B R M t ∧ border B = border P ∧ entry R i (M-1) = 0 := by
  have h₀ : Order (turn m M P) (turn n N Q) M N 1 := by
    refine ⟨C (-J)*y K^k,?_⟩
    rw [hp.turn_eqn hq hj hc]
    ring
  obtain ⟨W,h,hW⟩ := hp.moment hq hs hm hd hf hw (by simpa using h₀.power 1)
  obtain ⟨B,R,ha,hb,he⟩ := (h.poly_unit hs).jet (by omega) (by omega : 0 < t)
  exact ⟨B,R,ha,hb,(he i ht).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (hW.trans_lt hi))⟩

end J2.Moment
