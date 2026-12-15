module

public import J2.HorizontalStep.Turn

/-! # Divisibility at the first side of any translated horizontal place -/

@[expose] public section
noncomputable section
namespace J2.HorizontalStep
open MvPolynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q V : Plane K}
    {z : K} {ω v : Weight} {A T B m d : ℤ} {μ : Plane K → ℤ}

theorem Vertex.reduce (g : Vertex ω P A z v m d) (h : Transfer ω P A) (hm : Scales μ)
    (hv : Top ω V T) (hb : Top ω (jac P V) B)
    (hj : jac (face ω A P) (face ω B (jac P V)) = 0)
    (hk : Tracks ω P A (jac P V) B) (hx : Follows P A z v d (jac P V) B) :
    A ∣ (ω 0+ω 1)*μ (face v d (translateX z P)) := by
  induction hn : (A+T-ω 0-ω 1-B).toNat using Nat.strong_induction_on generalizing V T B with
  | h n ih =>
    have hle := hb.le (h.top.bound.jac hv.bound)
    rcases hle.eq_or_lt with he|hlt
    · have he' : B = A+T-(ω 0+ω 1) := by omega
      have ht : Tracks ω P A V T := by
        apply h.toAnchor.propagate hk hb hv
        intro w a b hw hp hq
        have hs : jac (face ω A P) (face ω T V) = face ω B (jac P V) := by
          rw [← h.top.bound.face_jac hv.bound,he]
        have hd := stop_row_degree h.up h.pos h.sum (homogeneous_face _ _ _)
          (homogeneous_face _ _ _) (by rw [← he']; exact homogeneous_face _ _ _)
          h.top.ne hv.ne hb.ne hs hj h.degree h.roots
        exact after_extrema h.up hw (homogeneous_face _ _ _) (homogeneous_face _ _ _) hd hp hq
      obtain ⟨a,ha,h₁,h₂⟩ := g.turn h.pos hv hb ht hx
      obtain ⟨b,hb',h₃,h₄⟩ := hx
      refine ⟨μ (face v d (translateX z P)) + μ (face v a (translateX z V)) -
        μ (face v b (translateX z (jac P V))),?_⟩
      linear_combination -hm.ratio g.edge ha g.pos h₂ h₁ + hm.ratio g.edge hb' g.pos h₄ h₃ +
        μ (face v d (translateX z P))*he'
    · have ht := h.toAnchor.track_gap hk hb hv hlt
      have hu := g.turn h.pos hv hb ht hx
      obtain ⟨U,t,b,hU,hB,hj',hd,r,c,hc,he⟩ := improve_defect h.top hv hb h.pos hlt hj
      have he' := (((hv.pow r).mul hb).C_mul hc)
      have hs : b = r*T+B := by rw [he] at hB; exact hB.unique he'
      refine ih (A+t-ω 0-ω 1-b).toNat (by omega) hU hB hj' ?_ ?_ rfl
      · rw [he,hs]
        exact ((ht.pow r).mul hk).scale hc
      rw [he,hs]
      exact hu.product hx r hc

/-- Any quantity scaling with powers on the first translated face
inherits the denominator of the original crossing. -/
theorem Vertex.dvd (g : Vertex ω P A z v m d) (h : Transfer ω P A)
    (k : Keller P Q) (hm : Scales μ) :
    A ∣ (ω 0+ω 1)*μ (face v d (translateX z P)) := by
  obtain ⟨t,ht⟩ := top_exists ω (nonzero_of_jac_ne k.jac_ne)
  obtain ⟨c,hc,hj⟩ := k
  have hb : Top ω (jac P Q) 0 := by rw [hj]; exact top_C _ hc
  apply g.reduce h hm ht hb
  · rw [hj,(isWeightedHomogeneous_C ω c).weightedHomogeneousComponent_same,jac_C_right]
  · rw [hj]; exact tracks_C hc
  rw [hj]; exact constant hc

end J2.HorizontalStep
