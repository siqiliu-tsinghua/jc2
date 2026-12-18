module

public import J2.Orbit363.Weights

/-! # Identities for the higher weighted tests -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

def tail (b α β : K) : Plane K :=
  MvPolynomial.C b*x K*y K^2+MvPolynomial.C α*y K+MvPolynomial.C β*x K^3

theorem tail_id : cubic b α β = y K^3+x K^2*tail b α β := by unfold cubic tail; ring

theorem second_id : y K*second b α β a z =
    cubic b α β*first b α β a z^2-MvPolynomial.C (z^8*β)*x K^5 := by
  simp only [second,first,map_pow,map_mul,map_ofNat]
  unfold cubic; ring

theorem aux_id : aux b α β a z = (y K+MvPolynomial.C b*x K^3)*first b α β a z^2+
    MvPolynomial.C β*x K^5*line b α β a^2 := by
  simp only [aux,first,map_pow,map_mul,map_ofNat]
  unfold cubic; ring

theorem third_id : y K*third b α β a z =
    (y K^2*first b α β a z+x K^2*tail b α β*line b α β a -
      MvPolynomial.C (z^4*b)*x K^3*y K)*first b α β a z^2 -
    MvPolynomial.C (z^4*β)*x K^5*line b α β a*(MvPolynomial.C (z^4)+y K*line b α β a) := by
  rw [third,mul_sub,← mul_assoc,second_id,aux_id,tail_id]
  simp only [first,map_mul,map_pow]
  ring

theorem fourth_id : y K*fourth b α 0 a z =
    (y K*first b α 0 a z*(y K*line b α 0 a+MvPolynomial.C (z^4))+
      x K^2*tail b α 0*line b α 0 a^2)*first b α 0 a z^2 := by
  rw [fourth,mul_sub,← mul_assoc,← mul_assoc,second_id,tail_id]
  simp only [first,map_pow,mul_zero,map_zero]
  ring

end J2.Orbit363
