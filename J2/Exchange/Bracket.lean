module

public import J2.Exchange.Scale
public import J2.LogDerivative

/-! # Exact local Jacobian through a polynomial exchange -/

@[expose] public section
noncomputable section
namespace J2.Exchange
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V : Plane K} {g : Polynomial K} {d k l n : ℕ} {J : K}

theorem radial_scale (U : Plane K) (d k : ℕ) (g : Polynomial K) :
    radial (↑(d*k:ℕ)) (scale d g U) = d*scale d g (radial k U) := by
  rw [radial,radial,scale,pderiv_subst,pderiv_mul,vertical_dx,
    show pderiv 0 (y K) = 0 from pderiv_X_of_ne (by decide),map_sub,map_mul,map_intCast,
    map_mul,subst_x]
  push_cast
  have he := scaled_diff_pow (x K) 0 d
  rw [show pderiv 0 (x K) = 1 from pderiv_X_self 0] at he
  linear_combination -vertical g*subst (x K^d*vertical g) (y K) (pderiv 0 U)*he

theorem euler (h : scale d g U = vertical g^k*P) :
    d*scale d g (radial k U) = vertical g^k * radial (↑(d*k:ℕ)) P := by
  rw [← radial_scale,h,radial,radial,pderiv_mul,pderiv_pow,vertical_dx]
  ring

theorem slope (h : scale d g U = vertical g^k*P) :
    vertical g * scale d g (pderiv 1 U) =
    vertical g * vertical g^k * pderiv 1 P + pderiv 1 (vertical g)*scale d g (radial k U) := by
  have he := congrArg (fun F => pderiv 1 F) h
  dsimp only [scale] at he
  rw [pderiv_subst,pderiv_mul,pderiv_pow (f := x K),
    show pderiv 1 (x K) = 0 from pderiv_X_of_ne (by decide),
    show pderiv 1 (y K) = 1 from pderiv_X_self 1,pderiv_mul] at he
  rw [radial,map_sub,map_mul,map_intCast,map_mul,h,Int.cast_natCast,scale,subst_x]
  linear_combination vertical g*he+P*scaled_diff_pow (vertical g) 1 k

theorem bracket (hg : g ≠ 0) (h : scale d g U = vertical g^k*P)
    (h' : scale d g V = vertical g^l*Q) :
    d*scale d g (localJac k l U V) = vertical g^(k+l)*localJac (↑(d*k:ℕ)) (↑(d*l:ℕ)) P Q := by
  have hn : vertical g ≠ 0 := fun h => hg (by rw [← border_vertical g,h,map_zero])
  apply mul_left_cancel₀ hn
  rw [localJac,localJac,map_sub,map_mul,map_mul,pow_add]
  linear_combination
    (d:Plane K)*scale d g (radial k U)*slope h'
    - (d:Plane K)*scale d g (radial l V)*slope h
    + vertical g*vertical g^l*pderiv 1 Q*euler h
    - vertical g*vertical g^k*pderiv 1 P*euler h'

theorem source [CharZero K] (hd : 0 < d) (hg : g ≠ 0)
    (h : scale d g U = vertical g^k*P) (h' : scale d g V = vertical g^l*Q)
    (hj : localJac (↑(d*k:ℕ)) (↑(d*l:ℕ)) P Q = C J*x K^(d*n)) (hn : n+1 = k+l) :
    localJac k l U V = C (J/d)*x K^n*vertical g := by
  apply injective hd hg
  apply mul_left_cancel₀ (show (d:Plane K) ≠ 0 by exact_mod_cast hd.ne')
  rw [bracket hg h h',hj,← hn,scale,map_mul,map_mul,subst_C,map_pow,subst_x,
    subst_vertical,mul_pow,← pow_mul,pow_succ]
  have he : (d:Plane K)*C (J/d) = C J := by
    rw [← map_natCast (C : K →+* Plane K),← map_mul,mul_div_cancel₀ _ (by exact_mod_cast hd.ne')]
  linear_combination -x K^(d*n)*vertical g^n*vertical g*he

end J2.Exchange
