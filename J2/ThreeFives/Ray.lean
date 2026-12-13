module

public import J2.ThreeFives.Source
public import J2.Cover.RationalProbe

/-! # A transverse direction for the terminal corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial TwoRoots Cover Residue

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K}

def slope (z : K) := (z^3)⁻¹
def offset (z t : K) := -3*slope z*z*t

def rise (t : K) := C t+x K*y K
def ray (z t : K) := C z+x K^2*rise t
def upper (d z t : K) := ray z t^2-C d*x K^4*ray z t
def lower (d z t : K) :=
  C (-3*slope z*z^2)*y K-C (3*slope z*z)*x K*rise t^2-C (slope z)*x K^3*rise t^3-
    C (offset z t)*x K*rise t+C (slope z*d)*x K*ray z t^2

abbrev X₀ (K : Type*) [Field K] := embed K (x K)
abbrev R (z t : K) := embed K (ray z t)
abbrev up (d z t : K) := embed K (upper d z t)
abbrev down (d z t : K) := embed K (lower d z t)/R z t

theorem slope_ne (hz : z ≠ 0) : slope z ≠ 0 := inv_ne_zero (pow_ne_zero _ hz)

theorem ray_border (z t : K) : border (ray z t) = Polynomial.C z := by simp [ray,border_x]

theorem ray_ne (hz : z ≠ 0) (t : K) : R z t ≠ 0 :=
  (OnAxis.poly _).ne (by rw [ray_border]; simpa using hz)

theorem top_up (d z t : K) : OnAxis (up d z t) (Polynomial.C (z^2)) := by
  have h := OnAxis.poly (upper d z t)
  simpa [up,upper,border_x,ray_border] using h

theorem top_down (hz : z ≠ 0) (d t : K) :
    OnAxis (down d z t) (Polynomial.C (-3*slope z*z)*Polynomial.X) := by
  have hr : OnAxis (R z t) (Polynomial.C z) := by rw [← ray_border z t]; exact OnAxis.poly _
  have hl : border (lower d z t) = Polynomial.C (-3*slope z*z^2)*Polynomial.X := by
    simp [lower,border_x,border_y]
  rw [down,div_eq_mul_inv]
  have hh := (OnAxis.poly (lower d z t)).mul (hr.inv hz)
  rw [hl,mul_right_comm,← map_mul,show -3*slope z*z^2*z⁻¹ = -3*slope z*z by field_simp] at hh
  exact hh

theorem identity (hz : z ≠ 0) (t d : K) :
    x K^3*lower d z t + C (slope z)*upper d z t*ray z t +
      C (offset z t)*x K^2*ray z t = 1 := by
  have ha : C (slope z)*C z^3 = (1 : Plane K) := by
    rw [← map_pow,← map_mul,slope,inv_mul_cancel₀ (pow_ne_zero _ hz),map_one]
  simp only [lower,upper,ray,rise,offset,map_neg,map_mul,map_pow,map_ofNat]
  linear_combination ha

theorem ray_line (hz : z ≠ 0) (t d : K) :
    X₀ K * down d z t + base K (slope z)*(X₀ K^(-2:ℤ)*up d z t)+base K (offset z t) =
      ((X₀ K)^2*R z t)⁻¹ := by
  have hx : X₀ K ≠ 0 := sx_ne K
  have hr := ray_ne hz t
  have h := congrArg (embed K) (identity hz t d)
  simp only [map_add,map_mul,map_pow,map_one] at h
  simp only [down,zpow_neg,zpow_ofNat]
  field_simp
  simp only [X₀,R,up,base,RingHom.comp_apply]
  linear_combination h

theorem ray_time (hz : z ≠ 0) (t d : K) :
    (X₀ K^2*R z t)⁻¹*((X₀ K^2*R z t)⁻¹*(X₀ K^(-2:ℤ)*up d z t)+base K d) =
      ((X₀ K^2)⁻¹)^3 := by
  have hx : X₀ K ≠ 0 := sx_ne K
  have hr := ray_ne hz t
  have hv : up d z t = R z t^2-base K d*X₀ K^4*R z t := by
    simp only [up,R,upper,X₀,base,RingHom.comp_apply,map_sub,map_pow,map_mul]
  rw [hv,zpow_neg,zpow_ofNat]
  field_simp
  ring

theorem zoom_ray (P : Plane K) (z t : K) :
    zoom 3 2 (near z t P) = subst (x K^2) (ray z t) P := by
  simp only [zoom,near,center,shiftY,ray,rise,subst_subst,map_add,map_mul,map_pow,subst_C,
    subst_x,subst_y]
  congr 2
  ring

end J2.ThreeFives
