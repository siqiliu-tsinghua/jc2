module

public import J2.TwentyFour396.Leading

/-! # Pulling a weight bound back through an invertible diagonal initial map -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial

variable {K : Type*} [Field K] {P U V Z : Plane K} {w : Weight} {A : ℤ}
    {a b α z : K} {r : ℕ}

private theorem first_term {i : Fin 2} (hu : Bound w (U-C a*X i) (w i-1)) :
    Bound w U (w i) ∧ face w (w i) U = C a*X i := by
  have ht := isWeightedHomogeneous_X K w i
  have hf := hu.face_zero (by omega : w i-1 < w i)
  rw [map_sub,face_C_mul,show face w (w i) (X i : Plane K) = X i from
    ht.weightedHomogeneousComponent_same,sub_eq_zero] at hf
  refine ⟨?_,hf⟩
  simpa using (hu.mono (by omega : w i-1 ≤ w i)).add ((bound_of_homogeneous ht).C_mul a)

theorem diagonal_down (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : Bound w (U-C a*x K) (w 0-1)) (hv : Bound w (V-C b*y K) (w 1-1))
    (hp : Bound w (subst U V P) A) : Bound w P A := by
  by_cases hn : P = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨m,ht⟩ := top_exists w hn
  obtain ⟨hu',heu⟩ := first_term hu
  obtain ⟨hv',hev⟩ := first_term hv
  apply ht.bound.mono
  by_contra! hlt
  have hz := hp.face_zero hlt
  rw [ht.bound.face_subst hu' hv',heu,hev] at hz
  have h := congrArg (subst (C a⁻¹*x K) (C b⁻¹*y K)) hz
  change subst _ _ (subst (C a*x K) (C b*y K) _) = _ at h
  rw [subst_subst,map_mul,map_mul,subst_C,subst_C,subst_x,subst_y,← mul_assoc,← mul_assoc,
    ← map_mul,← map_mul,mul_inv_cancel₀ ha,mul_inv_cancel₀ hb,map_one,one_mul,one_mul,
    subst_id,map_zero] at h
  exact ht.ne h

def undo (a h D : K) (T W : Plane K) : Plane K :=
  C a⁻¹*W^3-1+C h*T+C D*T^2

theorem Span.through (g : Span P r) (ha : a ≠ 0)
    (h D w : K) (Z : Plane K) :
    subst (x K*Z) (undo a h D (x K*Z) Z) (panel a h D (normal α a w r) r P) =
      C (unitAt a w^r)*Z^(3*r)*subst (x K) Z (lifted α r P) := by
  have he := congrArg (subst (x K) Z) g.cover
  rw [subst_subst,map_mul,map_pow,subst_x,subst_y,map_mul,map_pow,subst_y] at he
  have he' : subst (x K*Z) (undo a h D (x K*Z) Z) (adjust a h D) = Z^3 := by
    simp only [adjust,map_mul,map_add,map_sub,map_one,map_pow,subst_C,subst_x,subst_y,undo]
    rw [show C a⁻¹*Z^3-1+C h*(x K*Z)+C D*(x K*Z)^2+1-C h*(x K*Z)-C D*(x K*Z)^2 =
      C a⁻¹*Z^3 by ring,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  rw [panel,map_mul,subst_C,subst_subst,subst_x,he',he,lifted,map_mul,subst_C,normal,map_mul]
  ring

theorem Span.down (g : Span P r) (ha : a ≠ 0) (hz : z ≠ 0)
    (hw : Bound w Z 0) (hu : Bound w (x K*Z-C z*x K) (w 0-1))
    (hv : Bound w (V-C b*y K) (w 1-1)) (hb : b ≠ 0)
    (hp : Bound w (subst (x K) Z (lifted α r P)) A)
    (t h D : K) (R : Plane K) (he : subst (x K*Z) V R =
      subst (x K*Z) (undo a h D (x K*Z) Z) (panel a h D (normal α a t r) r P)) :
    Bound w R A := by
  apply diagonal_down hz hb hu hv
  rw [he,g.through ha]
  exact ((((hw.pow _).C_mul _).mul hp).mono (by simp))

end J2.TwentyFour396
