module

public import J2.ThreeEightyFour.AtlasTangentMap
import J2.Local.Diagonal

/-! # Local coordinates along a chosen tangent on the ramified disk -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {t : K}

def ray (z t : K) := shiftY 1 t + C z
def heavyX (z t : K) := x K*ray z t
def heavyY (a b c z t : K) :=
  ray z t^4 - C (z^4) - C (4*z^2*t)*heavyX z t + C (b*c)*heavyX z t^2 -
    C b*heavyX z t^3 + C (c/a)*heavyX z t^4 + C a⁻¹*heavyX z t^5

theorem ray_bound (z t : K) : Bound (inward 1 1) (ray z t) 0 :=
  ((bound_shiftY (w := inward 1 1) (n := 1) (by decide) t).mono
    (by decide)).add (bound_C _ z)

theorem ray_linear (z t : K) : Bound (inward 1 1) (heavyX z t-C z*x K) (-2) := by
  rw [heavyX,ray,mul_add,mul_comm (x K) (C z),add_sub_cancel_right]
  exact (bound_x K (inward 1 1)).mul (bound_shiftY (by decide) _)

theorem ray_quartic (z t : K) : Bound (inward 1 1)
    (ray z t^4 - C (z^4) - C (4*z^2*t)*heavyX z t - C (4*z^3)*y K) (-2) := by
  have hh : Bound (inward 1 1) (shiftY 1 t) (-1) := bound_shiftY (by decide) _
  have e : ray z t^4 - C (z^4) - C (4*z^2*t)*heavyX z t - C (4*z^3)*y K =
      C (6*z^2)*shiftY 1 t^2 + C (4*z)*shiftY 1 t^3 + shiftY 1 t^4 -
        C (4*z^2*t)*(heavyX z t-C z*x K) := by
    simp [ray,shiftY,map_ofNat]
    ring
  rw [e]
  exact ((((hh.pow 2).C_mul _).add (((hh.pow 3).C_mul _).mono
    (by decide))).add ((hh.pow 4).mono (by decide))).sub ((ray_linear z t).C_mul _)

theorem heavy_map [CharZero K] (a b c t : K) (hz : z ≠ 0) :
    TangentMap (heavyX z t) (heavyY a b c z t) z (4*z^3) := by
  have hx : Bound (inward 1 1) (heavyX z t) (-1) :=
    (bound_x K (inward 1 1)).mul (ray_bound z t)
  refine ⟨hz,mul_ne_zero (by norm_num) (pow_ne_zero _ hz),ray_linear z t,?_⟩
  rw [heavyY,add_sub_right_comm,add_sub_right_comm,sub_right_comm,add_sub_right_comm]
  exact ((((ray_quartic z t).add ((hx.pow 2).C_mul _)).sub
    (((hx.pow 3).C_mul _).mono (by decide))).add
    (((hx.pow 4).C_mul _).mono (by decide))).add (((hx.pow 5).C_mul _).mono (by decide))

theorem at_heavy (a b c z t : K) (P : Plane K) :
    subst (heavyX z t) (heavyY a b c z t)
      (subst (x K) (quint a b c (z^4) (4*z^2*t)) P) = tilt t (center z (onDisk P)) := by
  simp only [heavyY,onDisk,tilt,center,subst_subst,quint,stem,map_sub,map_add,map_mul,map_pow,
    subst_x,subst_C,subst_y]
  rw [heavyX,ray]
  ring_nf

end J2.ThreeEightyFour.Atlas
