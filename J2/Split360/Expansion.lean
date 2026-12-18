module

public import J2.Split360.Numerator
public import J2.Split360.Flux

/-! # Two Taylor coefficients of the positive roots -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private theorem recJet (h : Jet E k 15 128 P W f) (hi : i < 128) :
    (E:K[X])*(∑ l ∈ Finset.range (i+1), coeffX P l *
      ((0-(↑(i-l:ℕ):K[X]))*coeffX W (i-l))) =
    ∑ l ∈ Finset.range (i+1), coeffX W l *
      ((0-(↑(i-l:ℕ):K[X]))*coeffX P (i-l)) := by
  have H := coeffX_eq h.flow hi
  rw [coeffX_nat] at H
  simpa only [coeffX_mul,coeffX_radial,Int.cast_zero] using H

omit [IsAlgClosed K] in
theorem Jet.second (h : Jet 45 k 15 128 P W f) :
    2025*f^30*coeffX W 2 = f^k*Z P := by
  have h₁ := recJet h (by decide : 1 < 128)
  have h₂ := recJet h (by decide : 2 < 128)
  norm_num [Finset.sum_range_succ] at h₁ h₂
  rw [show 30=15*2 by decide,pow_mul,← h.first,← h.base,Z,quad,coeffX_zero]
  apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
  linear_combination -45*(border P)*h₂ - 44*coeffX P 1*h₁

set_option maxHeartbeats 800000 in
omit [IsAlgClosed K] in
theorem Jet.last (h : Jet 15 k 15 128 P W f) :
    151875*f^60*coeffX W 4 = f^k*U4 P := by
  have h₁ := recJet h (by decide : 1 < 128)
  have h₂ := recJet h (by decide : 2 < 128)
  have h₃ := recJet h (by decide : 3 < 128)
  have h₄ := recJet h (by decide : 4 < 128)
  norm_num [Finset.sum_range_succ] at h₁ h₂ h₃ h₄
  rw [show 60=15*4 by decide,pow_mul,← h.first,← h.base,U4,fourth,coeffX_zero]
  apply mul_left_cancel₀ (show (4:K[X]) ≠ 0 by norm_num)
  linear_combination -10125*((border P))^3*h₄ + 9900*((border P))^2*coeffX P 1*h₃ +
    (9450*((border P))^2*coeffX P 2-9570*(border P)*(coeffX P 1)^2)*h₂ +
    -(8100*((border P))^2*coeffX P 3-17400*(border P)*coeffX P 1*coeffX P 2+
      8932*(coeffX P 1)^3)*h₁

end J2.Split360
