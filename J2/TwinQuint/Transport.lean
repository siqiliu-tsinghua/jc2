module

public import J2.TwinQuint.Translate

/-! # The second and third source equations in the moving coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue IntegralAxis IntegralTwo

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

local notation "D" => derivative

/-- Twice the second coefficient and six times the third after using
V + T(V)/Z as the transverse coordinate. -/
def twice (T A H : K[X]) := 2*H-T^2*D (D A)

def six (T A M : K[X]) := -(3*T*D M+T^3*D (D (D A)))

def variation3 (A B F G : K[X]) := br 2 2 A G-F*D B-5*D F*B

omit [CharZero K] in
set_option maxHeartbeats 420000 in
theorem second_row (t : System A B (T*D A) (T*D B) H I N j h (C j*U) V) :
    vari 2 A B (twice T A H) (twice T B I) = 2*C j*U := by
  have h₁ := congrArg D t.angle
  have h₂ := congrArg D h₁
  have e := t.second
  simp only [vari,twice,br,map_add,map_sub,derivative_mul,derivative_pow,derivative_C,
    derivative_ofNat, map_zero] at h₁ h₂ e ⊢
  norm_num [map_ofNat] at h₁ h₂ e ⊢
  linear_combination 2*e - T^2*h₂ - 2*T*D T*h₁

omit [CharZero K] in
set_option maxHeartbeats 950000 in
theorem third_row (t : System A B (T*D A) (T*D B) H I N j h (C j*U) (C j*V)) :
    variation3 A B (six T A (twice T A H)) (6*N+six T B (twice T B I)) =
      6*C j*(V-D T*U-T*D U) := by
  have h₂ := congrArg D (congrArg D t.angle)
  have h₃ := congrArg D h₂
  have e := t.third
  have hh := second_row t
  have he := congrArg D hh
  simp only [variation3,six,twice,vari,br,map_add,map_sub,map_neg,derivative_mul,derivative_pow,
    derivative_C,derivative_ofNat,map_zero] at h₂ h₃ e hh he ⊢
  norm_num [map_ofNat] at h₂ h₃ e hh he ⊢
  linear_combination 6*e - 3*T*he - 3*D T*hh - T^3*h₃ - 3*T^2*D T*h₂

def stage (s u w g : K) := -3*w*u-s*g/3-5*s^3/27

theorem sources (s u w d : K) :
    ∃ g, second (s/3) (affine w d) = affine (3*w) g ∧
      third (s/3) (affine w d)-D (affine s u)*second (s/3) (affine w d)-
        affine s u*D (second (s/3) (affine w d)) = affine (-4*s*w) (stage s u w g) := by
  refine ⟨3*d+3*(s/3)^2,?_,?_⟩
  · simp only [second,affine,map_mul,map_add,map_pow,map_ofNat];ring
  have h : stage s u w (3*d+3*(s/3)^2) =
      -3*w*u-s*(3*d+3*(s/3)^2)/3-5*(s/3)^3 := by rw [stage];ring
  rw [h,show s*(3*d+3*(s/3)^2)/3 = s/3*(3*d+3*(s/3)^2) by ring]
  simp only [second,third,affine,map_add,map_sub,map_mul,map_neg,map_pow,derivative_C,
    derivative_X,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]
  have h₀ : C s = 3*C (s/3) := by rw [← map_ofNat C,← map_mul,mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
  rw [h₀]
  ring

end J2.TwinQuint
