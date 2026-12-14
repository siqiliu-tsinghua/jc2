module

public import J2.TwoFiftyTwo.Spectrum.Input
public import J2.ThreeFives.Pad

/-! # Polynomiality at the contracted reverse directions -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}
    {a e : K} {L : Type*} [Field L] {u v : L}

def middle (m : ℕ) (d : K) (U : Plane K) :=
  reindex (inward 2 1) (-(2:ℤ)*m) 1 (tilt d (Moment.turn m (2*m) U))

theorem Side.box (h : Side P r β c d) : Moment.Box (moved (r*3) β c P) (r*3) (2*(r*3)) := by
  refine ⟨h.rims.width,fun l hl => ?_⟩
  have := h.total l hl
  rw [wt_dir] at this
  rw [wt_axis]
  omega

theorem Side.reverse (h : Side P r β c d) :
    Bound (inward 2 1) (tilt d (Moment.turn (r*3) (2*(r*3)) (moved (r*3) β c P)))
      (-(2:ℤ)*↑(r*3:ℕ)) :=
  h.rims.reverse (by simpa [Level] using h.total)

theorem middle_height (m : ℕ) (d : K) (U : Plane K) :
    Bound (axis 1) (middle m d U) m := by
  apply reindex_y
  exact (Moment.turn_bound _ _ _).right.tilt (by decide) _

theorem turn_at (hp : Moment.Box U m (2*m)) (f : K →+* L) (hu : u ≠ 0) (hv : v ≠ 0) :
    atPair f u v (Moment.turn m (2*m) U) = u^(2*m)*(v^m*atPair f v⁻¹ u⁻¹ U) := by
  have he : mixed 1 0 = axis 1 := by ext i; fin_cases i <;> simp [axis]
  rw [Moment.turn,LinearMap.comp_apply,← he]
  rw [← ThreeFives.pole,ThreeFives.pole_at (reindex_y _ hp.right) f hu,
    at_reindex hp.left f hv]
  simp [axis]

theorem Side.moved_at (h : Side P r β c d) (f : K →+* L) (hu : u ≠ 0) (v : L) :
    atPair f u v (moved (r*3) β c P) =
      u^(r*3)*atPair f u ((u⁻¹)^3*(v+f c*u+f β)) P := by
  simp only [moved,tilt,raw,centerFace,at_subst,shiftY,at_x,at_y,map_add,map_mul,at_C,pow_one,
    at_reindex h.pos f hu,mixed_zero,mixed_one,neg_neg,zpow_one,zpow_natCast]
  rw [zpow_neg,zpow_ofNat,inv_pow]

theorem Side.middle_at (h : Side P r β c d) (f : K →+* L)
    (hu : u ≠ 0) (ht : u^2*v+f d*u ≠ 0) :
    let t := u^2*v+f d*u
    atPair f u v (middle (r*3) d (moved (r*3) β c P)) =
      atPair f t⁻¹ (t^3*(u⁻¹+f c*t⁻¹+f β)) P := by
  dsimp only
  rw [middle,at_reindex h.reverse f hu]
  simp only [inward,dir_zero,dir_one,neg_neg,zpow_ofNat,tilt,at_subst,shiftY,
    pow_one,map_add,map_mul,at_x,at_y,at_C]
  rw [turn_at h.box f hu ht,h.moved_at f (inv_ne_zero ht),inv_inv,inv_pow,
    ← mul_assoc ((u^2*v+f d*u)^(r*3)),mul_inv_cancel₀ (pow_ne_zero _ ht),one_mul,
    show -(2:ℤ)*↑(r*3:ℕ) = -↑(2*(r*3):ℕ) by omega,zpow_neg,zpow_natCast,
    ← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hu),one_mul]

end J2.TwoFiftyTwo.Spectrum
