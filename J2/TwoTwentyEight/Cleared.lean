module

public import J2.TwoTwentyEight.Ends
public import J2.TwoTwentyEight.Site
public import J2.Moment.ModelCharts
public import J2.Moment.Proper
public import J2.Eightfold.Full

/-! # A common clearing at both sevenfold roots -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ}

structure Cleared (P Q Z : Plane K) : Prop where
  xbound : Bound (axis 0) Z 7
  ybound : Bound (axis 1) P 32 → Bound (axis 1) Q 48 → Bound (axis 1) Z 30
  relation : x K^8 ∣ den K*Q-P*Z

theorem Sevens.tie (h : Sevens P Q f J) (e : EndPoint z ε) :
    Tie (center z P) (center z Q) 2 3 7 1 2 :=
  HundredEight.seven_chart (h.chart (e.order h) (by decide))

theorem Sevens.quiet {B u v : Plane K} (h : Sevens P Q f J)
    (b : Moment.Prepared P B u v 32 100) : Moment.Quiet B (u*(den K*Q)) 32 8 := by
  apply b.charts (r := 28) (by decide) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 2) (h.source.multiple _)
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [e.order h] at ht
    subst k
    refine ⟨(h.tie e).first,?_,fun i hi => by omega⟩
    rw [map_mul]
    exact (e.weight.mul (h.tie e).second).mono (by decide)
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩)
    (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Sevens.prepare (h : Sevens P Q f J) : ∃ B u v, Moment.Prepared P B u v 32 100 :=
  Moment.preparation (by rw [h.first]; exact h.monic.pow _)
    (by rw [h.first,natDegree_pow,h.degree]) (by decide) (by decide)

theorem Sevens.clear (h : Sevens P Q f J) : ∃ Z, Cleared P Q Z := by
  obtain ⟨B,u,v,b⟩ := h.prepare
  obtain ⟨Z,hx,hZ⟩ := b.clear (by decide) (by decide : 8 ≤ 100) (h.quiet b)
  refine ⟨Z,hx,fun hp hq => ?_,hZ⟩
  have hn : (border P).coeff 32 ≠ 0 := by rw [← slice_border,h.top]; exact one_ne_zero
  exact Moment.bound hp (den_monic.bound.mul hq) (by rw [wt_axis,idx_right]; decide) hn hx hZ

omit [CharZero K] [IsAlgClosed K] in
theorem Cleared.shift (c : Cleared P Q Z) (z : K) :
    x K^8 ∣ center z (den K*Q)-center z P*center z Z := by
  have he := map_dvd (center z) c.relation
  rw [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul _ P] at he
  exact he

theorem Cleared.low (c : Cleared P Q Z) (h : Sevens P Q f J) (e : EndPoint z ε) :
    Bound (inward 1 2) (center z Z) (-14) := by
  have hn : (border (center z P)).coeff 14 ≠ 0 := by
    obtain ⟨M,hm⟩ := h.factor
    rw [border_coeff]
    change entry (center z P) 0 (7*2) ≠ 0
    rw [e.lead hm h.first]
    apply pow_ne_zero
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using hm.left
    simpa using hm.right
  have hq : Bound (inward 1 2) (center z (den K*Q)) (-28) := by
    rw [map_mul]
    exact (e.weight.mul (h.tie e).second).mono (by decide)
  exact Moment.bound (N := 8) (h.tie e).first hq (by rw [wt_inward,idx_left,idx_right]; decide)
    hn (Eightfold.center_bound c.xbound z) (c.shift z)

theorem Cleared.site (c : Cleared P Q Z) (h : Sevens P Q f J) (hm : Mother f M)
    (e : EndPoint z ε) :
    Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J := by
  have t := h.tie e
  refine ⟨?_,h.jn,t.first,t.second,(c.low h e).C_mul ε,e.lead hm h.first,
    e.lead hm h.second,h.centered z,?_⟩
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using hm.left
    simpa using hm.right
  intro i j hi he
  have hw := x_dvd_entry (c.shift z) hi j
  rw [entry_sub,sub_eq_zero,map_mul,e.denominator,← coeffX_coeff,coeffX_vertical_mul] at hw
  obtain ⟨F,hF⟩ := weight_dvd (k := 21) t.second (i := i) (l := j-7) (by omega)
  have hh : (X^7*(X+C ε)^7*(X^(j-7)*F) : Polynomial K) = X^j*((X+C ε)^7*F) := by
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (by omega : 7 ≤ j)]
  rw [hF,hh,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
    eval_mul,eval_pow,eval_add,eval_X,eval_C,zero_add,e.seven] at hw
  rw [mul_left_comm,entry_scale,← hw,← mul_assoc,e.sq,one_mul,← coeffX_coeff,hF,
    coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]

end J2.TwoTwentyEight
