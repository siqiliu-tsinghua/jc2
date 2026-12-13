module

public import J2.Transfer.Stop

/-!
# Propagation of the denominator without a primitivity hypothesis

The Jacobian at each stage of the defect reduction is a scalar times a
product of earlier components. Their leading powers can be transported
separately. At defect zero, taking the difference of the two relative
weights gives the desired divisibility.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q V : Plane K} {ω v : Weight} {A B T a : ℤ}

structure Transfer (ω : Weight) (P : Plane K) (A : ℤ) : Prop extends Anchor ω P A where
  up : 0 < ω 1
  degree : 0 < (row (face ω A P)).natDegree
  roots : ∀ z : K, (row (face ω A P)).rootMultiplicity z ≠ (row (face ω A P)).natDegree

theorem Transfer.reach (h : Transfer ω P A)
    (hv : Top ω V T) (hb : Top ω (jac P V) B)
    (hj : jac (face ω A P) (face ω B (jac P V)) = 0)
    (hk : Tracks ω P A (jac P V) B) :
    ∃ (U : Plane K) (b t : ℤ), U ≠ 0 ∧ jac P U ≠ 0 ∧
      b = A+t-(ω 0+ω 1) ∧ Tracks ω P A U t ∧ Tracks ω P A (jac P U) b := by
  induction hn : (A+T-ω 0-ω 1-B).toNat using Nat.strong_induction_on generalizing V T B with
  | h n ih =>
    have hle := hb.le (h.top.bound.jac hv.bound)
    rcases hle.eq_or_lt with he|hlt
    · have he' : B = A+T-(ω 0+ω 1) := by omega
      refine ⟨V,B,T,hv.nonzero,hb.nonzero,he',h.toAnchor.propagate hk hb hv ?_,hk⟩
      intro w d e hw hp hq
      have ht : jac (face ω A P) (face ω T V) = face ω B (jac P V) := by
        rw [← h.top.bound.face_jac hv.bound,he]
      have hd := stop_row_degree h.up h.pos h.sum (homogeneous_face _ _ _)
        (homogeneous_face _ _ _) (by rw [← he']; exact homogeneous_face _ _ _)
        h.top.ne hv.ne hb.ne ht hj h.degree h.roots
      exact after_extrema h.up hw (homogeneous_face _ _ _) (homogeneous_face _ _ _) hd hp hq
    · have hv' := h.toAnchor.track_gap hk hb hv hlt
      obtain ⟨U,t,b,hu,hb',hj',hd,r,c,hc,he⟩ := improve_defect h.top hv hb h.pos hlt hj
      refine ih (A+t-ω 0-ω 1-b).toNat (by omega) hu hb' hj' ?_ rfl
      have he' := (((hv.pow r).mul hb).C_mul hc)
      rw [he] at hb' ⊢
      rw [hb'.unique he']
      exact ((hv'.pow r).mul hk).scale hc

theorem Transfer.dvd_beyond (h : Transfer ω P A) (k : Keller P Q)
    (hw : Beyond ω v) (hp : Top v P a) {μ : Plane K → ℤ} (hm : Scales μ) :
    A ∣ (ω 0+ω 1)*μ (face v a P) := by
  obtain ⟨t,ht⟩ := top_exists ω (nonzero_of_jac_ne k.jac_ne)
  obtain ⟨c,hc,hj⟩ := k
  have hb : Top ω (jac P Q) 0 := by rw [hj]; exact top_C _ hc
  have hz : jac (face ω A P) (face ω 0 (jac P Q)) = 0 := by
    rw [hj,(isWeightedHomogeneous_C ω c).weightedHomogeneousComponent_same,jac_C_right]
  have hr : Tracks ω P A (jac P Q) 0 := by rw [hj]; exact tracks_C hc
  obtain ⟨U,B,T,hu,hn,he,h₁,h₂⟩ := h.reach ht hb hz hr
  obtain ⟨x,hx⟩ := top_exists v hu
  obtain ⟨y,hy⟩ := top_exists v hn
  refine ⟨μ (face v a P)+μ (face v x U)-μ (face v y (jac P U)),?_⟩
  linear_combination -h₁.measure h.toAnchor hm hw hp hx + h₂.measure h.toAnchor hm hw hp hy +
    μ (face v a P)*he

theorem Transfer.dvd (h : Transfer ω P A) (k : Keller P Q)
    (hw : After ω v) (hp : Top v P a) {μ : Plane K → ℤ} (hm : Scales μ) :
    A ∣ (ω 0+ω 1)*μ (face v a P) := h.dvd_beyond k (.inl hw) hp hm

theorem Transfer.weight (h : Transfer ω P A) (k : Keller P Q) (hw : After ω v) (hp : Top v P a) :
    A ∣ (ω 0+ω 1)*a := by
  have ht := h.dvd k hw hp (scales_max v)
  have hf := top_of_homogeneous (homogeneous_face v a P) hp.ne
  rwa [hf.weightMax] at ht

end J2
