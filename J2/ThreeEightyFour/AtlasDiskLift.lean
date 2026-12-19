module

public import J2.ThreeEightyFour.AtlasRayBound

/-! # Reflecting the triple ray in the quotient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {d t : K}

theorem RayData.mul (h : RayData P r d) (hv : v ≠ 0)
    (h₁ : Bound (inward 1 1) U 0) (h₂ : face (inward 1 1) 0 U = C v) :
    RayData (U*P) r d := by
  obtain ⟨a,ha,hf⟩ := h.head
  have hl : Bound (inward 1 1) (U*P) (-((4*r:ℕ):ℤ)) := by
    simpa only [zero_add] using h₁.mul h.along
  refine ⟨hl,?_,v*a,mul_ne_zero hv ha,?_⟩
  · simpa only [zero_add] using (narrow h₁ (by decide : (1:ℤ) ≤ 2)).mul h.across
  · rw [← zero_add (-((4*r:ℕ):ℤ)),h₁.face_mul h.along,h₂,hf,map_mul,mul_assoc]

theorem RayData.scale (h : RayData P r d) (ha : a ≠ 0) : RayData (C a*P) r d :=
  h.mul ha (bound_C _ _) (isWeightedHomogeneous_C _ _).weightedHomogeneousComponent_same

theorem RayData.unit (h : RayData P r d) (hz : z ≠ 0) (t : K) (E : ℕ) :
    RayData (ray z t^E*P) r d := by
  have he : face (inward 1 1) 0 (ray z t) = C z := by
    rw [ray,map_add,(bound_shiftY (w := inward 1 1) (n := 1) (by decide) t).face_zero
      (by decide),zero_add]
    exact (isWeightedHomogeneous_C _ _).weightedHomogeneousComponent_same
  apply h.mul (pow_ne_zero E hz)
  · simpa using (ray_bound z t).pow E
  · simpa [he] using (ray_bound z t).face_pow E

theorem RayData.reflect [CharZero K] (h : RayData (subst U V P) r d)
    (hu : TangentMap U V a b) {e : K} (he : e*a = b*d) :
    RayData P r e := by
  have hp := hu.reflect le_rfl (by decide) h.along
  obtain ⟨α,hα,hf⟩ := h.head
  refine ⟨hp,hu.reflect (by decide) le_rfl h.across,α/(b^4)^r,
    div_ne_zero hα (pow_ne_zero _ (pow_ne_zero _ hu.bn)),?_⟩
  rw [hp.face_subst (hu.left le_rfl) (hu.right le_rfl (by decide)),inward_zero,inward_one] at hf
  apply (hu.auto le_rfl).1
  have hg : subst (C a*x K) (C b*y K) (tripleLine e) = C (b^4)*tripleLine d := by
    simp only [tripleLine,map_mul,map_sub,map_pow,subst_x,subst_y,subst_C]
    rw [← mul_assoc (C e),← map_mul,he,map_mul]
    ring
  rw [hf,hu.first_face le_rfl,hu.second_face,map_mul,subst_C,map_pow,hg,mul_pow,
    ← mul_assoc,← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hu.bn))]

theorem disk_lift [CharZero K] (h : RayData (tilt t (center z Q)) r d)
    (hd : onDisk P = y K^m * Q) (hz : z ≠ 0) (a b c : K) :
    RayData (subst (x K) (quint a b c (z^4) (4*z^2*t)) P) r (4*z^2*d) := by
  apply RayData.reflect (d := d) _ (heavy_map a b c t hz) (by ring)
  rw [at_heavy,hd,map_mul,map_mul,map_pow,map_pow]
  have he : tilt t (center z (y K)) = ray z t := by simp [tilt,center,ray]
  rw [he]
  exact h.unit hz t m

end J2.ThreeEightyFour.Atlas
