module

public import J2.ThreeEightyFour.HalfMinors

/-! # The two homogeneous relations forced by the four minors -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {M : ℕ → K[X]} {x y z t w v p r : K}

omit [IsAlgClosed K] in
theorem Readings.relations (h : Readings M w v r p x y z t) (m : Cap M) :
    (11*w^2-6*v)*x*z = (21*w^2-10*v)*y^2 ∧
    2*y*((45*w^2-16*v)*x^2*t-(182*w^2-32*v)*x*y*z+147*w^2*y^3) =
      w^2*(21*y^2-11*x*z)^2 := by
  obtain ⟨h₀,h₂,h₃⟩ := h.constraints m
  rw [h.e₀] at h₀
  rw [h.e₂,h.b₁] at h₂
  rw [h.e₄,h.b₃,h.b₁] at h₃
  constructor
  · linear_combination h₂-5*y*h₀/2
  linear_combination 4*h₃-16*x*y*z*h₀

omit [IsAlgClosed K] in
theorem Readings.bend (h : Readings M w v r p x y z t) (m : Cap M) (hw : w ≠ 0) :
    Bend (w^2) v x y z t := by
  obtain ⟨hl,hq⟩ := h.relations m
  by_cases hx : x = 0
  · exact .inl hx
  refine .inr ⟨hl,?_⟩
  by_cases hy : y = 0
  · subst y
    have hz : z = 0 := by simpa [hw,hx] using hq.symm
    subst z
    have ht := h.flat m hx
    rw [h.e₄] at ht
    linear_combination 4*(11*w^2-6*v)^2*x^2*ht
  apply mul_left_cancel₀ hy
  linear_combination (11*w^2-6*v)^2*hq -
    11*w^2*((11*w^2-6*v)*(21*y^2-11*x*z)+(21*(11*w^2-6*v)-11*(21*w^2-10*v))*y^2)*hl

omit [CharZero K] [IsAlgClosed K] in
theorem Bend.unscale {a : K} (ha : a ≠ 0) (h : Bend w v (a*x) (a*y) (a*z) (a*t)) :
    Bend w v x y z t := by
  rcases h with h|⟨hl,hq⟩
  · exact .inl ((mul_eq_zero.mp h).resolve_left ha)
  refine .inr ⟨?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination hl
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  linear_combination hq

theorem Column.impossible {P Q R : Plane K} {H : K[X]} {J : K} (h : Column P Q R H J) : False := by
  obtain ⟨f,g,s,t⟩ := h.site
  obtain ⟨V,r,w,c,d,b⟩ := t.rows
  have e := h.curve t b
  obtain ⟨M,hM,hm⟩ := h.moments
  apply terminal t.term t.jet h.mark e
  exact Bend.unscale t.term.unit ((hm.read t b).bend hM (h.mark.nonzero e))

end J2.ThreeEightyFour.Half
