module

public import J2.TwentyFour396.Expand

/-! # The small table through order three in the original local parameter -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {p q : ℕ → K[X]} {k h b : K} {s : Units3 K}

/-- Raw coefficients of the two tables at the heavy site. -/
structure Layers (p q : ℕ → K[X]) (b h k : K) : Prop where
  corner : Corner (p 0) (q 0) k
  top1 : (p 1).coeff 0 = 3*(1+b)
  top2 : (p 2).coeff 0 = 3*(1+b)^2+3*b
  top3 : (p 3).coeff 0 = (1+b)^3+6*b*(1+b)
  dp : ∀ n, n ≤ 3 → (p n).natDegree ≤ (21+n)/3
  dq : ∀ n, n ≤ 3 → (q n).natDegree ≤ (28+n)/3
  one : linear 1 (p 0) (q 0) (p 1) (q 1) = C (2*k)*X^16
  two : linear 2 (p 0) (q 0) (p 2) (q 2) + entry 1 1 (p 1) (q 1) = 0
  three : linear 3 (p 0) (q 0) (p 3) (q 3) + entry 2 1 (p 2) (q 1) +
    entry 1 2 (p 1) (q 2) = -2*C k*C h*X^17

/-- Taking out the first three unit coefficients leaves two free scalar variations. -/
structure Response (p : ℕ → K[X]) (s : Units3 K) (h a c : K) : Prop where
  first : p 1 = weight (s.e1 3) (p 0)
  second : p 2 - weight (s.e2 3) (p 0) = C a*X*(7*p 0-GD.radial (p 0))
  third : 11*(p 3 - weight (s.e3 3) (p 0) -
    weight (s.mix 3) (p 2 - weight (s.e2 3) (p 0))) =
    X*((75*C c-6*C h)*p 0-11*C c*GD.radial (p 0))

variable [CharZero K]

theorem Layers.response (d : Layers p q s.b h k) (r : s.Normal) :
    ∃ a c : K, Response p s h a c := by
  have g := d.corner
  obtain ⟨h₁,h₁'⟩ := g.first (p := p 1-weight (s.e1 3) (p 0))
    (q := q 1-weight (s.e1 4) (q 0))
    (by rw [coeff_sub,weight_coeff,d.top1,g.f0,Units3.e1,Units3.l1,Nat.cast_zero]; ring)
    ((natDegree_sub_le ..).trans (max_le (d.dp 1 (by decide)) (weight_bound _ g.df.le)))
    ((natDegree_sub_le ..).trans (max_le (d.dq 1 (by decide)) (weight_bound _ g.dg.le)))
    (by rw [linear_sub,d.one,Units3.one r g,sub_self])
  let u := p 2-weight (s.e2 3) (p 0)
  let v := q 2-weight (s.e2 4) (q 0)
  have hu : u.coeff 0 = 0 := by
    unfold u
    rw [coeff_sub,weight_coeff,d.top2,g.f0,
      Units3.e2,Units3.l1,Units3.l2,Nat.cast_zero]
    ring
  have du : u.natDegree ≤ 7 :=
    (natDegree_sub_le ..).trans (max_le (d.dp 2 (by decide)) (weight_bound _ g.df.le))
  have dv : v.natDegree ≤ 10 :=
    (natDegree_sub_le ..).trans (max_le (d.dq 2 (by decide)) (weight_bound _ (g.dg.le.trans (by decide))))
  have e₂ : linear 2 (p 0) (q 0) u v = 0 := by
    have ht := d.two
    rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₁'] at ht
    unfold u v
    rw [linear_sub]
    linear_combination ht - Units3.two r g
  obtain ⟨a,ha⟩ := g.second hu du dv e₂
  let y := p 3-weight (s.e3 3) (p 0)-weight (s.mix 3) u
  let z := q 3-weight (s.e3 4) (q 0)-weight (s.mix 4) v
  have hy : y.coeff 0 = 0 := by
    unfold y
    rw [coeff_sub,coeff_sub,weight_coeff,weight_coeff,hu,d.top3,g.f0,
      Units3.e3,Units3.l1,Units3.l2,Units3.l3,Nat.cast_zero]
    ring
  have dy : y.natDegree ≤ 8 := (natDegree_sub_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le (d.dp 3 (by decide))
      (weight_bound _ (g.df.le.trans (by decide))))) (weight_bound _ (du.trans (by decide))))
  have dz : z.natDegree ≤ 10 := (natDegree_sub_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le (d.dq 3 (by decide))
      (weight_bound _ (g.dg.le.trans (by decide))))) (weight_bound _ dv))
  have e₃ : linear 3 (p 0) (q 0) y z = -2*C k*C h*X^17 := by
    have ht := d.three
    rw [sub_eq_zero.mp h₁,sub_eq_zero.mp h₁',show p 2 = u+weight (s.e2 3) (p 0)
      from (sub_add_cancel ..).symm,show q 2 = v+weight (s.e2 4) (q 0)
      from (sub_add_cancel ..).symm,entry_add_left,entry_add_right] at ht
    unfold y z
    rw [linear_sub,linear_sub]
    linear_combination ht - Units3.three r g - s.mixed e₂
  obtain ⟨c,hc⟩ := g.third hy dy dz e₃
  exact ⟨a,c,sub_eq_zero.mp h₁,ha,hc⟩

end J2.TwentyFour396
