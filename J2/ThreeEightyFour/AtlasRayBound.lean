module

public import J2.ThreeEightyFour.AtlasDiskPoint
import J2.Orbit363.Return

/-! # The two orders and initial form on a triple ray -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {t d : K} {l : ℤ}

def tripleLine (d : K) := y K^3*(y K - C d*x K)

theorem triple_hom (d : K) (r : ℕ) :
    IsWeightedHomogeneous (inward 1 1) (tripleLine d^r) (-((4*r:ℕ):ℤ)) := by
  have hx : IsWeightedHomogeneous (inward 1 1) (x K) (-1) := isWeightedHomogeneous_X K _ 0
  have hy : IsWeightedHomogeneous (inward 1 1) (y K) (-1) := isWeightedHomogeneous_X K _ 1
  have hh := ((hy.pow 3).mul (hy.sub (hx.C_mul d))).pow r
  rw [show r • ((3:ℕ) • (-1:ℤ) + -1) = -((4*r:ℕ):ℤ) by simp; ring] at hh
  exact hh

theorem unscale (ha : a ≠ 0) {w : Weight} (h : Bound w (C a*P) l) : Bound w P l := by
  simpa [← mul_assoc,← map_mul,ha] using h.C_mul a⁻¹

theorem return_two (hp : Bound (inward 1 1) P (-(m:ℤ)))
    (hq : Bound (inward 1 1) (focus 1 1 m P) (-(n:ℤ))) :
    Bound (inward 2 1) P (-((m+n:ℕ):ℤ)) := by
  by_cases hn : P = 0
  · rw [hn]; exact bound_zero _ _
  obtain ⟨v,hv⟩ := top_exists (inward 2 1) hn
  have hu : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-((↑(1:ℕ):ℤ)*m)) := by simpa
  obtain ⟨ht,_⟩ := hv.focus_face (by decide) hu (by decide)
  rw [show dir (inward 2 1 0)
    ((↑(1:ℕ):ℤ)*inward 2 1 1-(↑(1:ℕ):ℤ)*inward 2 1 0) = inward 1 1 by
      norm_num [inward]] at ht
  have he := ht.le hq
  simp only [inward_zero,Nat.cast_one] at he
  exact hv.bound.mono (by omega)

structure RayData (P : Plane K) (r : ℕ) (d : K) : Prop where
  along : Bound (inward 1 1) P (-((4*r:ℕ):ℤ))
  across : Bound (inward 2 1) P (-((7*r:ℕ):ℤ))
  head : ∃ a : K, a ≠ 0 ∧ face (inward 1 1) (-((4*r:ℕ):ℤ)) P = C a*tripleLine d^r

theorem ray_data (hp : Bound (inward 1 1) P (-((4*r:ℕ):ℤ)))
    (ha : a ≠ 0) (h : border (C a*focus 1 1 (4*r) P) = f^r)
    (ht : f = (Polynomial.X-Polynomial.C t)^3*(Polynomial.X-Polynomial.C d))
    (hq : Bound (inward 1 1) (center t (C a*focus 1 1 (4*r) P)) (-((3*r:ℕ):ℤ))) :
    RayData (tilt t P) r (d-t) := by
  have hf : focus 1 1 (4*r) (tilt t P) = center t (focus 1 1 (4*r) P) := by
    have hh := (Orbit363.shift_focus (k := 1) (m := 4*r) (P := P) (by simpa) t 0).2
    simpa [tilt,center,shiftY] using hh
  have hr := hp.tilt (by decide) t
  refine ⟨hr,?_,a⁻¹,inv_ne_zero ha,?_⟩
  · rw [center,map_mul,subst_C] at hq
    rw [show 7*r = 4*r+3*r by omega]
    apply return_two hr
    rw [hf]
    exact unscale ha hq
  · apply profile_injective (homogeneous_face _ _ _) ((triple_hom _ _).C_mul _) (i := 1)
      (j := 0) (by decide) (by decide)
    change col _ = col _
    change J2.profile 1 _ = _
    rw [← hr.border_reindex 1]
    have hs : reindex (inward 1 1) (-((4*r:ℕ):ℤ)) 1 (tilt t P) =
        focus 1 1 (4*r) (tilt t P) := by simp [focus]
    rw [hs,hf,border_center]
    rw [map_mul,border_C,ht] at h
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ha)
    rw [← Polynomial.C_comp (p := Polynomial.X+Polynomial.C t),← Polynomial.mul_comp,h]
    rw [map_mul,col_C,map_pow,tripleLine,map_mul,map_pow,col_y,map_sub,map_mul,col_C,col_x]
    simp [Polynomial.mul_comp,Polynomial.sub_comp,Polynomial.pow_comp,
      ← mul_assoc,← map_mul,ha]
    ring

end J2.ThreeEightyFour.Atlas
