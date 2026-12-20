module

public import J2.TwoRoots.Bracket
public import J2.Poles.Face
public import J2.Univariate.Orders

/-! # Two coefficient equations on the elevenfold cover -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

private theorem equations (h : Poles.Face 3 4 4 26 12 P Q f J) :
    12*f^3*derivative (coeffX Q 1) + 11*coeffX P 1*derivative (f^4) -
      16*derivative (coeffX P 1)*f^4 - 15*derivative (f^3)*coeffX Q 1 = 0 ∧
    12*f^3*derivative (coeffX Q 2) + 11*coeffX P 1*derivative (coeffX Q 1) +
      10*coeffX P 2*derivative (f^4) - 16*derivative (coeffX P 2)*f^4 -
      15*derivative (coeffX P 1)*coeffX Q 1 - 14*derivative (f^3)*coeffX Q 2 = C J := by
  have he : localJac 12 16 P Q = x K^2*vertical (C J) := by
    rw [vertical_C,mul_comm]
    exact h.equation
  have h₁ := congrArg (fun T => coeffX T 1) he
  have h₂ := congrArg (fun T => coeffX T 2) he
  rw [coeffX_x_vertical] at h₁ h₂
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,
    Finset.sum_range_zero,coeffX_dy,coeffX_radial] at h₁ h₂
  norm_num [h.first,h.second] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination h₂

variable [CharZero K]

theorem first (h : Poles.Face 3 4 4 26 12 P Q f J) (hz : f.rootMultiplicity 0 = 1) :
    3*coeffX Q 1 = 4*f*coeffX P 1 := by
  have he := (equations h).1
  rw [derivative_pow,derivative_pow] at he
  have ht : RowRel 4 15 f (3*coeffX Q 1-4*f*coeffX P 1) := by
    unfold RowRel
    apply mul_left_cancel₀ (pow_ne_zero 2 h.monic.ne_zero)
    rw [map_sub,derivative_mul,derivative_ofNat,derivative_mul,derivative_mul,derivative_ofNat]
    push_cast at *
    simp only [map_ofNat] at he
    linear_combination he
  by_contra hn
  have hd := ht.orders (by decide) h.monic.ne_zero (sub_ne_zero.mpr hn)
    (by rw [h.degree]; decide) 0
  rw [hz] at hd
  omega

/-- The second defect, multiplied by nine times the square of the common row. -/
def defect (f p u v : K[X]) := f^2*(9*v-12*f*u)-2*p^2

omit [CharZero K] in
private theorem second_aux (f p q A B : K[X])
    (h₁ : 3*q = 4*f*p)
    (h₂ : 12*f^3*derivative B + 11*p*derivative q + 10*A*derivative (f^4) -
      16*derivative A*f^4 - 15*derivative p*q - 14*derivative (f^3)*B = C J) :
    6*(2*f*derivative (defect f p A B)-11*derivative f*defect f p A B) = 9*C J := by
  have he := congrArg (derivative (R := K)) h₁
  unfold defect
  simp only [map_sub,derivative_mul,derivative_pow,derivative_ofNat] at h₂ he ⊢
  push_cast at *
  simp only [map_ofNat] at h₂ ⊢
  linear_combination 9*h₂-33*p*he+45*derivative p*h₁

theorem second (h : Poles.Face 3 4 4 26 12 P Q f J) (hz : f.rootMultiplicity 0 = 1) :
    ∃ W : K[X], 6*(2*f*derivative W-11*derivative f*W) = 9*C J ∧
      f^2 ∣ W+2*coeffX P 1^2 := by
  refine ⟨_,second_aux _ _ _ _ _ (first h hz) (equations h).2,?_⟩
  rw [defect,sub_add_cancel]
  exact dvd_mul_right _ _

end J2.Twelve400
