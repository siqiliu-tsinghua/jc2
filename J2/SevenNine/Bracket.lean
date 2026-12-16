module

public import J2.SevenNine.Bound

/-! # Changing the local bracket in the two components of a quadratic extension -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open MvPolynomial Residue Light

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

private theorem dup_dy (A : Plane K) : pderiv 1 (dup A) = 2*y K*dup (pderiv 1 A) := by
  rw [dup,pderiv_subst]
  simp [x,y]
  ring

private theorem dup_radial (e : ℤ) (A : Plane K) : radial e (dup A) = dup (radial e A) := by
  rw [dup,radial_subst_y]
  simp [y]

private theorem pair_radial (e : ℤ) (A B : Plane K) :
    radial e (pair A B) = pair (radial e A) (radial e B) := by
  rw [pair,pair,← dup_radial,← dup_radial]
  simp only [radial,map_add,pderiv_mul,y,pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0)]
  ring

private theorem pair_dy (A B : Plane K) :
    pderiv 1 (pair A B) = 2*y K*dup (pderiv 1 A)+dup B+2*y K^2*dup (pderiv 1 B) := by
  rw [pair,map_add,pderiv_mul,dup_dy,dup_dy,show pderiv 1 (y K) = 1 from pderiv_X_self _]
  ring

variable {E : Plane K}

theorem pair_bracket (A B D E : Plane K) :
    localJac 42 54 (pair A B) (pair D E) =
    pair (2*y K*(localJac 42 54 A E+localJac 42 54 B D)+radial 42 A*E-B*radial 54 D)
      (2*localJac 42 54 A D+2*y K*localJac 42 54 B E+radial 42 B*E-B*radial 54 E) := by
  rw [localJac,pair_radial,pair_radial,pair_dy,pair_dy]
  simp only [pair,localJac,map_add,map_sub,map_mul,map_ofNat,show dup (y K) = y K^2 from subst_y ..]
  ring

theorem pair_source (G : Polynomial K) (j : K) :
    C j*(x K^91*moveY G^3) =
    pair (C j*x K^91*(-3*y K*along G-along G^3))
      (C j*x K^91*(y K+3*along G^2)) := by
  simp only [pair,dup,map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,
    subst_along,subst_x,subst_y,subst_C,moveY]
  ring

def op (u : Polynomial K) (P : Plane K) :=
  x K^6*pderiv 0 P-pderiv 0 (arg u)*pderiv 1 P

theorem rise_dy (u : Polynomial K) : pderiv 1 (arg u) = x K^6 := by
  simp [arg,x,y,along_dy]

private theorem xr (n : ℕ) (P : Plane K) :
    radial n (x K^n*P) = -(x K^(n+1)*pderiv 0 P) := by
  have h : radial n (x K^n) = 0 := by
    rw [radial,Int.cast_natCast,scaled_diff_pow,pderiv_X_self,mul_one,sub_self]
  have he := radial_mul (n:ℤ) 0 (x K^n) P
  rw [h,add_zero,zero_mul,zero_add] at he
  rw [he,radial,Int.cast_zero,pow_succ]
  ring

private theorem xy (n : ℕ) (P : Plane K) : pderiv 1 (x K^n*P) = x K^n*pderiv 1 P := by
  simp [x]

theorem rise_radial (h : rise u A = x K^n*P) :
    x K^6*rise u (radial n A) = -(x K^(n+1)*op u P) := by
  have he := radial_subst_y n A (arg u)
  have hd := pderiv_subst (x K) (arg u) A 1
  unfold rise at h ⊢
  rw [h,xr] at he
  rw [h,xy,rise_dy,show pderiv 1 (x K) = 0 from pderiv_X_of_ne (by decide),mul_zero,zero_add] at hd
  rw [op,pow_succ]
  linear_combination -x K^6*he - x K*pderiv 0 (arg u)*hd

theorem rise_local (h : rise u A = x K^n*P) (g : rise u D = x K^m*Q) :
    x K^6*rise u (localJac n m A D) = -(x K^(n+m+1)*jac P Q) := by
  have he := localJac_subst_y n m A D (arg u)
  unfold rise at h g ⊢
  rw [h,g,rise_dy,localJac,xr,xr,xy,xy] at he
  rw [mul_comm,← he,jac,pow_succ,pow_add,pow_succ,pow_succ]
  ring

structure Source (P Q S R : Plane K) (u G : Polynomial K) (j : K) : Prop where
  even : 2*arg u*(jac P R+jac S Q)+op u P*R-S*op u Q =
    C j*(-3*arg u*along G-along G^3)
  odd : 2*jac P Q+2*arg u*jac S R+op u S*R-S*op u R =
    C j*(arg u+3*along G^2)

theorem transform (hp : rise u A = x K^42*P) (hs : rise u B = x K^42*S)
    (hq : rise u D = x K^54*Q) (hr : rise u E = x K^54*R)
    (hj : localJac 42 54 (pair A B) (pair D E) = C J*(x K^91*moveY G^3)) :
    Source P Q S R u G (-J) := by
  rw [pair_bracket,pair_source] at hj
  obtain ⟨he,ho⟩ := pair_injective hj
  have hx : rise u (x K) = x K := subst_x ..
  have hy : rise u (y K) = arg u := subst_y ..
  have hz : rise u (C J) = C J := subst_C ..
  have hw : rise u (along G) = along G := subst_along ..
  have hn : x K^97 ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have h₁ := rise_radial (n := 42) hp
  have h₂ := rise_radial (n := 54) hq
  have h₃ := rise_radial (n := 42) hs
  have h₄ := rise_radial (n := 54) hr
  have h₅ := rise_local (n := 42) (m := 54) hp hr
  have h₆ := rise_local (n := 42) (m := 54) hs hq
  have h₇ := rise_local (n := 42) (m := 54) hp hq
  have h₈ := rise_local (n := 42) (m := 54) hs hr
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  replace he := congrArg (rise u) he
  replace ho := congrArg (rise u) ho
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_neg,hx,hy,hz,hw,hs,hr] at he ho
  constructor
  · rw [map_neg]
    apply mul_left_cancel₀ hn
    linear_combination -x K^6*he+2*arg u*(h₅+h₆)+x K^54*R*h₁-x K^42*S*h₂
  rw [map_neg]
  apply mul_left_cancel₀ hn
  linear_combination -x K^6*ho+2*h₇+2*arg u*h₈+x K^54*R*h₃-x K^42*S*h₄

end J2.SevenNine
