module

public import J2.DoubleSeven.Twin
public import J2.TwoTwentyEight.Cleared
public import J2.Moment.Charts

/-! # Clearing the two sevenfold poles in degree forty -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ} {ε : K}

open TwoTwentyEight

/-- The local equations needed at the two endpoints. No monic
division in the original column is assumed. -/
structure PairFace (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Face 2 3 4 3 20 P Q f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1

omit [CharZero K] [IsAlgClosed K] in
theorem Twin.pairFace (h : Twin P Q R f J) : PairFace P Q f J :=
  ⟨h.toFace,h.leftRoot,h.rightRoot,h.simple⟩

abbrev Sextic (f M : Polynomial K) := PairFactor f M 7 6

omit [CharZero K] [IsAlgClosed K] in
theorem PairFace.factor (h : PairFace P Q f J) : ∃ M, Sextic f M :=
  pair_factor h.toFace h.leftRoot h.rightRoot rfl

omit [CharZero K] [IsAlgClosed K] in
theorem Twin.factor (h : Twin P Q R f J) : ∃ M, Sextic f M := h.pairFace.factor

theorem Sextic.reduce (hm : Sextic f M) (h : Twin P Q R f J) :
    ∃ T : Polynomial K, T.natDegree = 7 ∧
      17*derivative (span K)*M*T-span K*derivative M*T-4*span K*M*derivative T = 1 := by
  obtain ⟨T,ht,he⟩ := PairFactor.reduce hm h.toFace (by decide) h.simple
  refine ⟨T,by omega,?_⟩
  norm_num at he
  linear_combination he

omit [CharZero K] [IsAlgClosed K] in
theorem PairFace.order (d : PairFace P Q f J) (h : EndPoint z ε) :
    f.rootMultiplicity z = 7 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact d.leftRoot
  exact d.rightRoot

omit [CharZero K] [IsAlgClosed K] in
theorem Twin.order (d : Twin P Q R f J) (h : EndPoint z ε) :
    f.rootMultiplicity z = 7 := d.pairFace.order h

omit [CharZero K] [IsAlgClosed K] in
theorem Sextic.lead (hm : Sextic f M) (h : EndPoint z ε) (hd : border P = f^k) :
    entry (center z P) 0 (7*k) = (ε*M.eval z)^k := by
  rw [entry,← border_coeff,border_center,hd,hm.factor,pow_comp,mul_comp,pow_comp,h.shift,
    mul_pow X (X+C ε) 7,mul_assoc,mul_pow,← pow_mul]
  have hy (g : Polynomial K) (n : ℕ) : (X^n*g).coeff n = g.eval 0 := by
    rw [← coeff_zero_eq_eval_zero]
    simpa only [zero_add] using coeff_X_pow_mul g n 0
  rw [hy,eval_pow,eval_mul,eval_pow,eval_add,eval_X,eval_C,zero_add,h.seven,
    eval_comp,eval_add,eval_X,eval_C,zero_add]

structure Clearing (P Q Z : Plane K) : Prop where
  xbound : Bound (axis 0) Z 7
  ybound : Bound (axis 1) Z 34
  relation : x K^8 ∣ den K*Q-P*Z

theorem PairFace.tie (h : PairFace P Q f J) (e : EndPoint z ε) :
    Tie (center z P) (center z Q) 2 3 7 1 2 :=
  HundredEight.seven_chart (h.chart (h.order e) (by decide))

theorem Twin.tie (h : Twin P Q R f J) (e : EndPoint z ε) :
    Tie (center z P) (center z Q) 2 3 7 1 2 := h.pairFace.tie e

theorem Twin.quiet (h : Twin P Q R f J) : Moment.Quiet P (den K*Q) 40 8 := by
  apply Moment.quiet_of_charts (r := 28) h.table.monic (by decide) (by decide : 0 < 1)
    (by decide : 0 < 2) (h.source.multiple _)
  intro z k hk ht
  rw [h.first,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint z ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [h.order e] at ht
    subst k
    refine ⟨(h.tie e).first,?_,fun i hi => by omega⟩
    rw [map_mul]
    exact (e.weight.mul (h.tie e).second).mono (by decide)
  have hh := h.simple z (fun he => hd ⟨_,Or.inl ⟨he,rfl⟩⟩)
    (fun he => hd ⟨_,Or.inr ⟨he,rfl⟩⟩)
  rw [show k = 2 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

theorem Twin.clear (h : Twin P Q R f J) : ∃ Z, Clearing P Q Z := by
  have hq : Bound (axis 1) Q 60 := h.table.second.axis_of_level (by decide)
  obtain ⟨Z,h₁,h₂,hZ⟩ := h.quiet.clear h.table.monic (by decide) (den_monic.bound.mul hq)
  exact ⟨Z,h₂,h₁,hZ⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Clearing.shift (c : Clearing P Q Z) (z : K) :
    x K^8 ∣ center z (den K*Q)-center z P*center z Z := by
  have he := map_dvd (center z) c.relation
  rw [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul _ P] at he
  exact he

theorem Clearing.low_of (c : Clearing P Q Z) (h : PairFace P Q f J) (e : EndPoint z ε) :
    Bound (inward 1 2) (center z Z) (-14) := by
  have hn : (border (center z P)).coeff 14 ≠ 0 := by
    obtain ⟨M,hm⟩ := h.factor
    rw [border_coeff]
    change entry (center z P) 0 (7*2) ≠ 0
    rw [hm.lead e h.first]
    apply pow_ne_zero
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using hm.left
    simpa using hm.right
  have hq : Bound (inward 1 2) (center z (den K*Q)) (-28) := by
    rw [map_mul]
    exact (e.weight.mul (h.tie e).second).mono (by decide)
  exact Moment.bound (N := 8) (h.tie e).first hq (by rw [wt_inward,idx_left,idx_right]; decide)
    hn (Eightfold.center_bound c.xbound z) (c.shift z)

theorem Clearing.low (c : Clearing P Q Z) (h : Twin P Q R f J) (e : EndPoint z ε) :
    Bound (inward 1 2) (center z Z) (-14) :=
  c.low_of h.pairFace e

theorem Clearing.site_of (c : Clearing P Q Z) (h : PairFace P Q f J) (hm : Sextic f M)
    (e : EndPoint z ε) :
    Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J := by
  have t := h.tie e
  refine ⟨?_,h.jn,t.first,t.second,(c.low_of h e).C_mul ε,hm.lead e h.first,
    hm.lead e h.second,h.centered z,?_⟩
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

theorem Clearing.site (c : Clearing P Q Z) (h : Twin P Q R f J) (hm : Sextic f M)
    (e : EndPoint z ε) :
    Site (center z P) (center z Q) (MvPolynomial.C ε*center z Z) (ε*M.eval z) J :=
  c.site_of h.pairFace hm e

end J2.DoubleSeven
