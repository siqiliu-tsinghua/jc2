module

public import J2.Octuple380.Lower
public import J2.IntegralAxis.Power

/-! # Removing the polar part of the two octuple centres -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Residue Poles
open scoped Classical

open IntegralAxis TwoRoots IntegralThree MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T W S : Plane K}
    {f g A B R : Polynomial K} {z a b c d u v w J : K} {i j m n k e l : ℕ}

open Cover

def curve (d b e : K) (Y : Plane K) := C d*(Y-C b)^2+C e

def openChart (d b e : K) (n : ℕ) (P : Plane K) :=
  subst (x K+curve d b e (y K)) (y K) (chart 2 n P)

def ray (a b c : K) : Plane K :=
  x K^7*y K+C a+C b*x K^3+C c*(x K^3)^2

def slope (a c d : K) : Plane K :=
  -(C d*(2*C a*y K+x K^5*(C c+x K*y K)^2))

theorem ray_border (a b c : K) : border (ray a b c) = Polynomial.C a := by simp [ray]

theorem slope_border (a c d : K) :
    border (slope a c d) = Polynomial.C (-(d*(2*a)))*Polynomial.X := by
  simp [slope,mul_assoc,map_ofNat]

theorem ray_identity (ha : a ≠ 0) (b c : K) :
    let d := (a^2)⁻¹
    let e := -(d*(2*a*c))
    let X := X₀ K
    X*embed K (slope a c d) + base K d*(X⁻¹^3*embed K (ray a b c)-base K b)^2 +
      base K e = (X⁻¹^3)^2 := by
  intro d e X
  have hi : base K d*(base K a)^2 = 1 := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero 2 ha),map_one]
  have hx : X ≠ 0 := sx_ne K
  have eu : embed K (x K) = X := rfl
  have ec (u : K) : embed K (C u) = base K u := rfl
  simp only [e,slope,ray,map_neg,map_mul,map_pow,map_add,ec,eu,map_ofNat,inv_pow]
  field_simp
  linear_combination hi

theorem edge [CharZero K] (ha : a ≠ 0) (hp : Bound (dir 1 1) P n)
    (hg : Grid P 1 2 n) (he : 3*n = m+k)
    (ht : Bound (inward 7 3) (OneForty.near a b c P) (-(m:ℤ))) :
    Bound (dir (-1) 3) (openChart (a^2)⁻¹ b (-((a^2)⁻¹*(2*a*c))) n P) k := by
  let d := (a^2)⁻¹
  let e := -(d*(2*a*c))
  let Z := reindex (inward 7 3) (-(m:ℤ)) 1 (OneForty.near a b c P)
  have hu : subst (x K^3) (ray a b c) P = x K^m*Z := by
    simpa only [Z,zoom,OneForty.near,subst_subst,map_add,map_mul,map_pow,subst_y,
      subst_x,subst_C,ray,Nat.cast_ofNat] using zoom_eq (a := 7) (b := 3) ht
  have hd : -(d*(2*a)) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ ha)) (mul_ne_zero (by norm_num) ha))
  have hf : OnAxis (embed K (slope a c d)) (Polynomial.C (-(d*(2*a)))*Polynomial.X) :=
    slope_border a c d ▸ OnAxis.poly _
  have hw : OnAxis (embed K (ray a b c)) (Polynomial.C a) := ray_border a b c ▸ OnAxis.poly _
  have hb : OnAxis (embed K (x K)^(k:ℤ)*readRat (dir (-1) 3) (openChart d b e n P)
      (embed K (slope a c d)) (embed K (ray a b c))) (border Z) := by
    have hx := sx_ne K
    have h₃ : embed K (x K)^(-(3:ℤ)) = (X₀ K)⁻¹^3 := by rw [zpow_neg,inv_pow]; rfl
    rw [readRat,dir_zero,dir_one,neg_neg,zpow_one,h₃,openChart,at_subst,map_add,at_y,
      at_x,curve,map_add,map_mul,map_pow,map_sub,at_y,at_C,at_C,at_C,← add_assoc,ray_identity ha,
      chart_at_power 3 (by decide : 0 < 2) hp hg,hu,map_mul,map_pow,← pow_mul,he,pow_add,zpow_natCast]
    convert OnAxis.poly Z using 1
    unfold X₀
    rw [inv_pow,inv_pow]
    field_simp
  have hb' : Bound (dir 3 (-1)) (subst (y K) (x K) (openChart d b e n P)) k := by
    refine OnAxis.bound (by decide) ha hd hw hf (p := border Z) ?_
    simpa only [readRat,at_subst,at_x,at_y,dir_zero,dir_one] using hb
  have he' := hb'.subst (bound_y K (dir (-1) 3)) (bound_x K (dir (-1) 3))
  rwa [subst_subst,subst_x,subst_y,subst_id] at he'

end J2.Octuple380
