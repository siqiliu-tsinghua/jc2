module

public import J2.TwoThirtyOne.End
public import J2.TwoTwentyEight.Ends
public import J2.Poles.SharpBox
public import J2.Poles.BoxMoment
public import J2.Moment.ModelCharts

/-! # Clearing the two quartic roots on the rectangular branch -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue TwoThirtyOne TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q Z R : Plane K} {f u : Polynomial K} {J z ε : K}

structure Bounded (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Quartics P Q f J where
  hp : Moment.Box P 6 18
  hq : Moment.Box Q 21 63

section
omit [CharZero K] [IsAlgClosed K]

theorem quad_eq : quad K = vertical (span K) := by
  rw [quad,span,map_mul,map_sub,vertical_X,map_one,map_one]

theorem quad_box : Moment.Box (quad K) 0 2 :=
  ⟨(bound_y K _).mul ((bound_y K _).sub (bound_C _ _)),
    (bound_y K _).mul ((bound_y K _).sub ((bound_C _ _).mono (by decide)))⟩

theorem quad_monic : MonicY (quad K) 2 := by
  rw [quad_eq]
  exact monic_vertical span_monic span_degree

theorem quad_weight (e : EndPoint z ε) :
    Bound (inward 5 7) (center z (quad K)) (-5) := by
  rw [quad_eq,center_vertical,e.shift,map_mul,vertical_X,map_add,vertical_X,vertical_C]
  exact (bound_y K _).mul (((bound_y K _).mono (by decide : (-5:ℤ) ≤ 0)).add (bound_C _ _))

theorem Bounded.order (h : Bounded P Q f J) (e : EndPoint z ε) :
    f.rootMultiplicity z = 4 := by
  rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h.leftRoot
  exact h.rightRoot

end

theorem Bounded.tie (h : Bounded P Q f J) (e : EndPoint z ε) :
    Tie (center z P) (center z Q) 2 7 4 5 7 := by
  have hc := h.chart (h.order e) (by decide)
  obtain ⟨_,_,path,_,t⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 5 7) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  exact t

theorem Bounded.numerator (h : Bounded P Q f J) (e : EndPoint z ε) :
    Bound (inward 5 7) (center z (quad K^3*Q)) (-155) := by
  rw [map_mul,map_pow]
  exact (((quad_weight e).pow 3).mul (h.tie e).second).mono (by decide)

theorem Bounded.quiet (h : Bounded P Q f J) (b : Moment.Model (P^3) R u 54 500) :
    Moment.Quiet R (along u*(quad K^3*Q)) 54 6 := by
  apply b.rational_charts (r := 155) (by decide) (by decide) (by decide : 0 < 5)
    (by decide : 0 < 7) ((h.source.multiple _).denominator (by decide : 0 < 3))
  intro t k hk ht
  rw [map_pow,h.first,← pow_mul,order_pow h.monic.ne_zero] at ht
  by_cases hd : ∃ ε, EndPoint t ε
  · obtain ⟨ε,e⟩ := hd
    left
    rw [h.order e] at ht
    subst k
    rw [map_pow]
    exact ⟨(h.tie e).first.inward_power 3,h.numerator e,fun i hi => by omega⟩
  have hh := three_orders h.monic.ne_zero (fun he : t = 0 => hd ⟨_,Or.inl ⟨he,rfl⟩⟩)
    (fun he : t = 1 => hd ⟨_,Or.inr ⟨he,rfl⟩⟩) zero_ne_one
  rw [h.leftRoot,h.rightRoot,h.degree] at hh
  rw [show k = 6 by omega]
  right
  exact ⟨by decide,fun i hi => by omega⟩

theorem Bounded.clear (h : Bounded P Q f J) (b : Moment.Model (P^3) R u 54 500) :
    ∃ Z, Moment.Box Z 5 15 ∧ x K^6 ∣ quad K^3*Q-P^3*Z := by
  obtain ⟨Z,h₁,h₂,hZ⟩ := b.clear (by decide) (by decide : 6 ≤ 500)
    (((quad_box.pow 3).mul h.hq).right) (h.quiet b)
  exact ⟨Z,⟨h₂,h₁⟩,hZ⟩

theorem Bounded.low (h : Bounded P Q f J) (hZ : Moment.Box Z 5 15)
    (hd : x K^6 ∣ quad K^3*Q-P^3*Z) (e : EndPoint z ε) :
    Bound (inward 5 7) (center z Z) (-35) := by
  have hs := (h.chart (h.order e) (by decide)).first
  have hn : (border (center z P^3)).coeff 24 ≠ 0 := by
    rw [map_pow]
    have hu := coeff_natTrailingDegree_ne_zero.mpr (pow_ne_zero 3 hs.ne)
    rw [trailing_pow _ hs.ne,hs.ord] at hu
    exact hu
  have he := map_dvd (center z) hd
  rw [map_pow,show center z (x K) = x K from subst_x ..,map_sub,map_mul _ (P^3),map_pow] at he
  exact Moment.bound (N := 6) ((h.tie e).first.inward_power 3) (h.numerator e)
    (by rw [wt_inward,idx_left,idx_right]; decide) hn (hZ.centered z).left he

theorem Bounded.divides (h : Bounded P Q f J) (hZ : Moment.Box Z 5 15)
    (hd : x K^6 ∣ quad K^3*Q-P^3*Z) : span K^2 ∣ coeffX Z 4 := by
  have hl (t a : K) (e : EndPoint t a) : X^2 ∣ (coeffX Z 4).comp (X+C t) := by
    rw [← coeffX_center]
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeffX_coeff]
    by_contra hn
    have := h.low hZ hd e _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at this
    omega
  exact span_dvd (hl _ _ (.inl ⟨rfl,rfl⟩)) (hl _ _ (.inr ⟨rfl,rfl⟩))

end J2.TwoFiftyTwo
