module

public import J2.DoubleSeven.Capped
public import J2.Moment.ProperJet

/-! # Detecting two sevenfold roots with a nonconstant highest coefficient -/

@[expose] public section
noncomputable section
namespace J2.ExtraSeven
open Polynomial Residue Poles Moment DoubleSeven TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V Z : Plane K} {f W G : K[X]} {J z b : K} {i j : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem origin (h : Face 2 3 4 3 20 P Q f J) : (slice P 40).eval 0 = 1 := by
  rw [slice_border,h.first,← show (f^2).natDegree = 40 by rw [natDegree_pow,h.degree],
    coeff_natDegree,(h.monic.pow 2).leadingCoeff]

theorem clear (h : PairFace P Q f J) (hp : Bound (axis 1) P 40)
    (hq : Bound (axis 1) Q 60) :
    ∃ B u Z, Model P B u 40 128 ∧ Quiet B (along u*(den K*Q)) 40 8 ∧ Clearing P Q Z := by
  obtain ⟨B,u,m⟩ := model hp (origin h.toFace) 128
  have hu : Quiet B (along u*(den K*Q)) 40 8 := by
    apply m.charts (r := 28) (by decide) (by decide) (by decide : 0 < 1)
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
  obtain ⟨Z,hy,hx,hZ⟩ := m.clear (by decide) (by decide) (den_monic.bound.mul hq) hu
  exact ⟨B,u,Z,m,hu,hx,hy,hZ⟩

theorem no_pair_cap (h : PairFace P Q f J) (hp : Box P 8 40) (hq : Box Q 12 60) : False := by
  obtain ⟨M,d⟩ := h.factor
  obtain ⟨_,_,Z,_,_,t⟩ := clear h hp.right hq.right
  obtain ⟨N,A,z,s⟩ := t.centre_of h hp hq
  obtain ⟨y,a,b⟩ := t.pair_of s h d
  exact Sample.opposite s.left s.right a b

/-- At least one of the first two moments detects the fourth row
of a pair. The proper numerator has both prescribed sixth powers. -/
theorem pair_signal (h : PairFace P Q f J) (hp : Bound (axis 1) P 40)
    (hq : Bound (axis 1) Q 60) (h₀ : AtIndex P Q 40 128 4 0)
    (h₁ : AtIndex P (y K^1*Q) 40 128 4 0) : False := by
  obtain ⟨B,u,Z,m,hv,t⟩ := clear h hp hq
  have e : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  obtain ⟨W,hW,hc⟩ := (m.prepared (by decide)).proper (D := span K^7) (k := 13)
    (by decide) den_monic hv t.relation h₀ (by decide) (by decide)
  have hd : (span K^7).natDegree = 13+1 := by rw [natDegree_pow,span_degree]
  have hw := hW.bound (l := 2) (by decide) (by
    intro j hj hj'
    interval_cases j
    · exact hc
    exact hW.read (m.prepared (by decide)) (by decide) hd den_monic hv t.relation
      (by decide) (by decide) hj' h₁)
  have he := ends_dvd (k := 14) (fun _ _ e => t.low_of h e) (i := 4) (l := 6) (by decide)
  have hu : span K^6 ∣ W :=
    (dvd_sub_right he).mp ((pow_dvd_pow (span K) (by decide : 6 ≤ 7)).trans hW.rem)
  have hn : W = 0 := by
    by_contra hn
    have hi := natDegree_le_of_dvd hu hn
    rw [natDegree_pow,span_degree] at hi
    omega
  have h₇ := hW.rem
  rw [hn,sub_zero] at h₇
  obtain ⟨A,ha⟩ := h₇
  apply (t.units_of h e).1
  have ha' : coeffX Z 4 = span K^6*(span K*A) := by rw [ha,pow_succ,mul_assoc]
  rw [e.value ha']
  simp [span]

end J2.ExtraSeven
