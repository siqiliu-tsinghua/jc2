module

public import J2.ThreeNinetyEight.ElevenOrbit

/-! # A moving quartic with prescribed shift at the last corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Orbit363
omit [IsAlgClosed K]

structure WeightAt (G W : Plane K) (z a θ : K) : Prop extends Rank G 4 where
  grid : Four G 0
  edge : border G = X^4-C (z^4)
  drop : ∃ U, atFive z a W G = x K^2*U ∧ border U = C (4*z^3)*(X+C θ)

theorem weight_at (hz : z ≠ 0) (a θ : K) (W : Plane K) :
    ∃ G, WeightAt G W z a θ := by
  obtain ⟨b,U,hU,hu⟩ := first_drop hz 0 0 0 a W
  let α := 4*z*(θ-b)
  let G := first 0 α 0 (4*z^2*a) z
  have he : border G = X^4-C (z^4) := by simp [G,first,Orbit363.line]; ring
  have hy : Bound (axis 1) (y K) 1 := bound_y K _
  have hx : Bound (axis 1) (x K) 0 := bound_x K _
  have hb : Bound (axis 1) (Orbit363.line 0 α 0 (4*z^2*a)) 3 := by
    simp only [Orbit363.line,cubic,map_zero,zero_mul,add_zero]
    exact (((hy.pow 3).mono (by decide)).add
      ((((hx.pow 2).mul hy).C_mul α).mono (by decide))).sub
      ((hx.C_mul _).mono (by decide))
  refine ⟨G,⟨?_,by rw [he]; exact monic_X_pow_sub_C _ (by decide),
    by rw [he,natDegree_X_pow_sub_C]⟩,first_fit.grid,he,?_⟩
  · exact ((hy.mul hb).mono (by decide)).sub ((bound_C _ _).mono (by decide))
  have hG : G = first 0 0 0 (4*z^2*a) z + x K^2*(MvPolynomial.C α*y K^2) := by
    simp [G,first,Orbit363.line,cubic]
    ring
  refine ⟨U+MvPolynomial.C α*atFive z a W (y K)^2,?_,?_⟩
  · rw [hG,map_add,hU,map_mul,map_pow,atFive_x,map_mul,atFive_C,map_pow,mul_add]
  simp only [map_add,map_mul,map_pow,border_C,hu,atFive_origin,α,map_sub,map_ofNat]
  ring

omit [CharZero K] in
theorem WeightAt.product (h : WeightAt G W z a θ) (j p : ℕ) :
    ∃ U, atFive z a W (y K^j*G^p) = x K^(2*p)*U ∧
      border U = C (z^j*(4*z^3)^p)*(X+C θ)^p := by
  obtain ⟨V,hv,he⟩ := h.drop
  refine ⟨atFive z a W (y K)^j*V^p,?_,?_⟩
  · rw [map_mul,map_pow,map_pow,hv,mul_pow,← pow_mul,mul_left_comm]
  rw [map_mul,map_pow,map_pow,atFive_origin,he,mul_pow]
  simp only [map_mul,map_pow,mul_assoc]

end J2.ThreeNinetyEight.ExtraEleven
