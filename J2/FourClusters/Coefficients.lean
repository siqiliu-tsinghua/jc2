module

public import J2.FourClusters.Balance

/-! # The seven nonconstant rows of the two quartic factors -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

theorem Quart.product_coeff (F H : Quart K) (n : ℕ) :
    (F.poly*H.poly).coeff n = ∑ i ∈ Finset.range (n+1),
      F.poly.coeff i * H.poly.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => F.poly.coeff i*H.poly.coeff j)]

theorem Quart.coefficient (F : Quart K) (n : ℕ) :
    F.poly.coeff n = (if 4=n then 1 else 0) + (if 3=n then F.g₃ else 0) +
      (if 2=n then F.g₂ else 0) + (if 1=n then F.g₁ else 0) +
      (if n=0 then F.g₀ else 0) := by
  simp [Quart.poly,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X,eq_comm]

theorem Balance.rows (h : Balance G z r s v w) :
    5*r = 2*G.g₃ ∧ 4*s+6*r^2 = G.g₃^2+2*G.g₂ ∧
    v+9*r*s = 2*G.g₁+2*G.g₃*G.g₂ ∧
    w+z*G.g₀+2*r*v+3*s^2 = 2*G.g₀+2*G.g₃*G.g₁+G.g₂^2 ∧
    2*r*w+s*v+3*r*z*G.g₀ = 2*G.g₃*G.g₀+2*G.g₂*G.g₁ ∧
    w*s+3*s*z*G.g₀ = 2*G.g₂*G.g₀+G.g₁^2 ∧ v*z*G.g₀ = 2*G.g₁*G.g₀ := by
  have he (i : ℕ) := congrArg (fun f : K[X] => f.coeff i) h.product
  simp only [pow_two,Quart.product_coeff] at he
  have h₇ := he 7
  have h₆ := he 6
  have h₅ := he 5
  have h₄ := he 4
  have h₃ := he 3
  have h₂ := he 2
  have h₁ := he 1
  norm_num [Finset.sum_range_succ,Quart.coefficient]
    at h₇ h₆ h₅ h₄ h₃ h₂ h₁
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination h₇
  · linear_combination h₆
  · linear_combination h₅
  · linear_combination h₄
  · linear_combination h₃
  · linear_combination h₂
  linear_combination h₁

/-- Rescale the cubic coefficient by ten to avoid fractions in the
remaining five equations. The two next coefficients are fixed by
the seventh and sixth rows of the square. -/
structure LowerRows (p y g k z v w : K) : Prop where
  constant : z*w = k
  fifth : v = 2*g+4*p*y
  fourth : w+z*k+8*p*v+3*(10*p^2+y)^2 = 2*k+20*p*g+(18*p^2+2*y)^2
  third : 8*p*w+(10*p^2+y)*v+12*p*z*k = 20*p*k+2*(18*p^2+2*y)*g
  second : w*(10*p^2+y)+3*(10*p^2+y)*z*k = 2*(18*p^2+2*y)*k+g^2
  first : v*z*k = 2*g*k

theorem Balance.lower [CharZero K] (h : Balance G z r s v w) :
    ∃ p y, G.g₃ = 10*p ∧ G.g₂ = 18*p^2+2*y ∧ r = 4*p ∧ s = 10*p^2+y ∧
      LowerRows p y G.g₁ G.g₀ z v w := by
  let p := G.g₃/10
  let y := G.g₂/2-9*p^2
  obtain ⟨h₇,h₆,h₅,h₄,h₃,h₂,h₁⟩ := h.rows
  have hp : G.g₃ = 10*p := by unfold p; ring
  have hy : G.g₂ = 18*p^2+2*y := by unfold y; ring
  have hr : r = 4*p := by linear_combination h₇/5+2*hp/5
  rw [hp,hy,hr] at h₆
  have hs : s = 10*p^2+y := by linear_combination h₆/4
  simp only [hp,hy,hr,hs] at h₅ h₄ h₃ h₂
  refine ⟨p,y,hp,hy,hr,hs,h.constant,?_,?_,?_,h₂,h₁⟩
  · linear_combination h₅
  · linear_combination h₄
  linear_combination h₃

end J2.FourClusters
