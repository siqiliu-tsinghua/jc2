module

public import J2.Sixteen400.Row
public import J2.Residue.Lead

/-! # Reading the second variation without fractions -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

variable [CharZero K] {A₀ B₀ Z : Plane K}

private theorem divisibility (h : border R = border T^4) (ht : border T ≠ 0)
    (he : R^3-(T^3+x K^5*U)^4-A₀*x K^8*(T^3+x K^5*U)^2*R-
      B₀*x K^12*(T^3+x K^5*U)^3 = x K^14*H) :
    ∃ V, R = T^4+x K^5*V := by
  have hu : x K^5 ∣ R-T^4 := by
    apply x_pow_cancel (P := R^2+R*T^4+T^8) (by
      rw [map_add,map_add,map_mul,map_pow,h,map_pow,map_pow,
        show (border T^4)^2+border T^4*border T^4+border T^8 = 3*border T^8 by ring]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
    refine ⟨4*T^9*U+6*x K^5*T^6*U^2+4*x K^10*T^3*U^3+x K^15*U^4+
      A₀*x K^3*(T^3+x K^5*U)^2*R+B₀*x K^7*(T^3+x K^5*U)^3+x K^9*H,?_⟩
    linear_combination he
  obtain ⟨V,hV⟩ := hu
  exact ⟨V,by rw [← hV]; ring⟩

set_option maxHeartbeats 900000 in
omit [CharZero K] in
private theorem expansion (T U V A B t : Plane K) :
    let P := T^3+t^5*U
    let R := T^4+t^5*V
    ∃ G, 3*(R^3-P^4-A*t^8*P^2*R-B*t^12*P^3) =
      t^5*((3*T^8+t^5*(3*V+4*T*U)*T^4)*(3*V-4*T*U-t^3*A*T^2) -
        t^5*T^6*(2*U^2+2*t^3*A*T*U+3*t^2*B*T^3)+t^10*G) := by
  refine ⟨3*(V^3-4*T^3*U^3-t^5*U^4-A*t^3*(T^4*U^2+2*T^3*U*V+t^5*U^2*V)-
    B*t^2*(3*T^6*U+3*t^5*T^3*U^2+t^10*U^3)),?_⟩
  ring

theorem defect (ht : border T ≠ 0) (h : border R = border T^4)
    (hp : P = T^3+x K^5*U)
    (he : R^3-P^4-A₀*x K^8*P^2*R-B₀*x K^12*P^3 = x K^14*H) :
    ∃ (V Z G S : Plane K), R = T^4+x K^5*V ∧ 3*V-4*T*U-x K^3*A₀*T^2 = x K^5*Z ∧
      T^2*G = 2*U^2+2*x K^3*A₀*T*U+x K^4*S ∧ border T^6*border S = 3*border H := by
  subst P
  obtain ⟨V,rfl⟩ := divisibility h ht he
  obtain ⟨G,hG⟩ := expansion T U V A₀ B₀ (x K)
  rw [he,show 3*(x K^14*H) = x K^5*(3*x K^9*H) by ring] at hG
  have hx := pow_ne_zero 5 (MvPolynomial.X_ne_zero (σ := Fin 2) (R := K) 0)
  have hg := mul_left_cancel₀ hx hG
  have hv : x K^5 ∣ 3*V-4*T*U-x K^3*A₀*T^2 := by
    apply x_pow_cancel (P := 3*T^8+x K^5*(3*V+4*T*U)*T^4)
      (by simp [map_ofNat,pow_ne_zero 8 ht])
    refine ⟨3*x K^4*H+T^6*(2*U^2+2*x K^3*A₀*T*U+3*x K^2*B₀*T^3)-x K^5*G,?_⟩
    linear_combination -hg
  obtain ⟨Z,hZ⟩ := hv
  rw [hZ] at hg
  let M := 3*Z-3*x K^2*B₀*T
  have hs : T^6*(T^2*M-2*U^2-2*x K^3*A₀*T*U) =
      x K^4*(3*H-x K*((3*V+4*T*U)*T^4*Z+G)) := by
    apply mul_left_cancel₀ hx
    unfold M
    linear_combination -hg
  obtain ⟨S,hS⟩ := x_pow_cancel (P := T^6) (by rw [map_pow]; exact pow_ne_zero 6 ht) (show
    x K^4 ∣ T^6*(T^2*M-2*U^2-2*x K^3*A₀*T*U) from ⟨_,hs⟩)
  refine ⟨V,Z,M,S,rfl,hZ,by linear_combination hS,?_⟩
  rw [hS,mul_left_comm] at hs
  simpa [map_ofNat] using congrArg border (mul_left_cancel₀ (pow_ne_zero 4 (MvPolynomial.X_ne_zero
    (σ := Fin 2) (R := K) 0)) hs)

end J2.Sixteen400
