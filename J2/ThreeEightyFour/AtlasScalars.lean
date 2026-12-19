module

public import J2.ThreeEightyFour.AtlasFaces

/-! # Constants for the common affine change of variables -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

structure Scale (z v d e κ l t a c q w b : K) : Prop where
  an : a ≠ 0
  dn : d ≠ 0
  cn : c ≠ 0
  qn : q ≠ 0
  wn : w ≠ 0
  bn : b ≠ 0
  erase : z*(d/z) = d
  shear : d-(z-v)*(d/z) = ((z-v)*a)*q
  line : d*(-κ⁻¹)*((z-v)*a) = 1
  weight : e*c = 3*w^2*d
  f : c*κ^2*d^2*(z*a)^2 = -1
  g : d*c*l*d^3*(z*a) = b
  h : d^2*c*(l/κ)^2*d^4 = -b^2
  det : d^2*c^2*(e/3)*d*(z*a)^2*((z-v)*a)^2 = -w^2
  g₂ : d*c*t*a^2*d = w
  h₂ : d^2*c*(t^2/(κ^2*z^2))*a^2 = -w^2

theorem scale_exists [CharZero K] (hz : z ≠ 0) (hv : v ≠ 0) (hzv : z ≠ v) (hd : d ≠ 0)
    (hk : κ ≠ 0) (hl : l ≠ 0) (ht : t ≠ 0) (he : -d*t^2 = e/3*z^2*(z-v)^2) :
    ∃ a c q w b, Scale z v d e κ l t a c q w b := by
  let a := -κ/(d*(z-v))
  let c := -(z-v)^2/(κ^4*z^2)
  let w := -t/(κ^2*z^2)
  let q := d*v/(z*(z-v)*a)
  let b := d*c*l*d^3*(z*a)
  have hδ := sub_ne_zero.mpr hzv
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hk) (mul_ne_zero hd hδ)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hδ))
    (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ hz))
  have hw : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero (pow_ne_zero _ hk)
    (pow_ne_zero _ hz))
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero hd hv) (mul_ne_zero (mul_ne_zero hz hδ) ha)
  have hb : b ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hc) hl) (pow_ne_zero _ hd)) (mul_ne_zero hz ha)
  have hf : c*κ^2*d^2*(z*a)^2 = -1 := by
    unfold a c
    field_simp
  have hr : d*((z-v)*a) = -κ := by unfold a; field_simp
  have hs : e*c = 3*w^2*d := by
    unfold w c
    field_simp
    linear_combination 3*he
  refine ⟨a,c,q,w,b,ha,hd,hc,hq,hw,hb,mul_div_cancel₀ _ hz,?_,?_,hs,hf,rfl,?_,?_,?_,?_⟩
  · unfold q
    field_simp
    ring
  · rw [mul_right_comm,hr]; field_simp
  · unfold b
    field_simp
    linear_combination hf
  · calc
      _ = e*c/(3*d)*(c*d^2*(z*a)^2)*(d*((z-v)*a))^2 := by field_simp
      _ = -w^2 := by rw [hs,hr]; field_simp; linear_combination hf
  · unfold w
    field_simp
    linear_combination hf
  · unfold w
    field_simp
    linear_combination hf

end J2.ThreeEightyFour.Atlas
