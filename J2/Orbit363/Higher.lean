module

public import J2.Orbit363.AtFive

/-! # Leading rows of the three higher tests -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

theorem second_drop (hz : z ≠ 0)
    (hU : atFive z a W (first b α β t z) = x K^2*U)
    (hb : border U = C (4*z^3)*(X+C θ)) :
    ∃ V, atFive z a W (second b α β t z) = x K^4*V ∧
      border V = C (16*z^8)*(X+C θ)^2 := by
  let φ := atFive z a W
  let H := φ (cubic b α β)
  refine drop_y (H := H*U^2-MvPolynomial.C (z^8*β)*x K) (n := 4) (a := a) (W := W)
    hz ?_ ?_
  · rw [← map_mul,second_id,map_sub,map_mul,map_pow,hU,map_mul,atFive_C,map_pow,atFive_x]
    unfold H φ
    ring
  simp only [H,φ,map_sub,map_mul,map_pow,hb,border_C,border_x,atFive_top,map_ofNat]
  ring

theorem third_drop (hz : z ≠ 0)
    (hU : atFive z a W (first b α β t z) = x K^2*U) :
    ∃ V, atFive z a W (third b α β t z) = x K^5*V ∧ border V = C (-2*β*z^10) := by
  let Y := atFive z a W (y K)
  let Z := atFive z a W (tail b α β)
  let T := atFive z a W (line b α β t)
  let S := x K*(Y^2*U+Z*T-MvPolynomial.C (z^4*b)*x K*Y)*U^2-
    MvPolynomial.C (z^4*β)*T*(MvPolynomial.C (z^4)+Y*T)
  refine drop_y (H := S) (n := 5) (a := a) (W := W) hz ?_ ?_
  · rw [← map_mul,third_id]
    simp only [map_sub,map_add,map_mul,map_pow,hU,atFive_C,atFive_x]
    unfold S Y Z T
    simp only [map_mul,map_pow]
    ring
  simp only [S,Y,T,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat,border_x,border_C,
    atFive_origin,atFive_line]
  ring

theorem fourth_drop (hz : z ≠ 0)
    (hU : atFive z a W (first b α 0 t z) = x K^2*U)
    (hb : border U = C (4*z^3)*(X+C θ)) :
    ∃ V, atFive z a W (fourth b α 0 t z) = x K^6*V ∧
      border V = C (128*z^13)*(X+C θ)^3 + C (16*α*z^12)*(X+C θ)^2 := by
  let Y := atFive z a W (y K)
  let Z := atFive z a W (tail b α 0)
  let T := atFive z a W (line b α 0 t)
  let S := (Y*U*(Y*T+MvPolynomial.C (z^4))+Z*T^2)*U^2
  refine drop_y (H := S) (n := 6) (a := a) (W := W) hz ?_ ?_
  · rw [← map_mul,fourth_id]
    simp only [map_add,map_mul,map_pow,hU,atFive_C,atFive_x]
    unfold S Y Z T
    simp only [map_pow]
    ring
  simp only [S,Y,Z,T,map_add,map_mul,map_pow,hb,border_C,atFive_origin,atFive_line,
    atFive_tail,map_ofNat]
  ring

end J2.Orbit363
