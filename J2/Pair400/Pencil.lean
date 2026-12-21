module

public import J2.Pair400.Curve

/-! # 将曲线近似搬到双变量多项式环 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open TwoRoots
local notation "MC" => MvPolynomial.C
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

open GD
variable {D E : K[X]}

def tube (D : K[X]) := x K^5*y K+along D
def place (T : Plane K) := x K*T^2
def den (d : K) (T : Plane K) := (place T-1)*MC d⁻¹

theorem tube_border (D : K[X]) : border (tube D) = Polynomial.C (D.eval 0) := by
  simp [tube,border_along]

theorem den_border (T : Plane K) (d : K) :
    border (den d T) = -Polynomial.C d⁻¹ := by
  simp [den,place]

theorem lift_agree (h : Agree 5 f g) : x K^5 ∣ along f - along g := by
  obtain ⟨A,ha⟩ := h
  rw [← map_sub,ha,map_mul,map_pow,along_X]
  exact dvd_mul_right ..

theorem place_agree (D : K[X]) :
    x K^5 ∣ place (tube D)-along (Polynomial.X*D^2) := by
  refine ⟨x K*y K*(tube D+along D),?_⟩
  rw [place,tube,map_mul,map_pow,along_X]
  ring

theorem tube_first (hd : d ≠ 0) (he : Agree 5 E (Polynomial.X*D^2*(E-Polynomial.C d))) :
    x K^5 ∣ place (tube D)-den d (tube D)*along E := by
  have he' := lift_agree he
  rw [map_mul,map_sub,along_C] at he'
  have hn : MC d*MC d⁻¹ = (1:Plane K) := by rw [← map_mul,mul_inv_cancel₀ hd,map_one]
  have hh := dvd_sub he' (dvd_mul_of_dvd_left (place_agree D) (along E-MC d))
  convert dvd_mul_of_dvd_left hh (MC d⁻¹) using 1
  rw [den]
  linear_combination -(place (tube D))*hn

theorem tube_second (hh : Agree 5 D (aim d p (Polynomial.X*D^2) E)) :
    x K^5 ∣ tube D+den d (tube D)*along (p.comp E) := by
  have he := lift_agree hh
  rw [aim,map_mul,map_mul,map_sub,map_one,along_C] at he
  convert dvd_add (dvd_add (dvd_mul_right (x K^5) (y K)) he)
    (dvd_mul_of_dvd_left (place_agree D) (MC d⁻¹*along (p.comp E))) using 1
  rw [tube,den]
  ring
end J2.Pair400
