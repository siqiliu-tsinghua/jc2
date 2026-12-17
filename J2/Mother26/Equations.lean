module

public import J2.Mother26.Basis
public import J2.Mother26.Angle.Obstruction

/-! # The five measured zeros imply the angular obstruction -/

@[expose] public section
noncomputable section
namespace J2.Mother26.Test
open MvPolynomial Residue GD

variable {K : Type*} [Field K] {P Q T : Plane K} {f g k : Polynomial K}
    {L u z v α c B E γ η t : K}

structure Equations (s : ℕ → K → K) (γ η : K) : Prop where
  row₀ : s 0 0 = 0
  row₁ : s 1 0 = 0
  row₂ : s 2 1+γ*s 1 1+η*s 0 1 = 0
  row₃ : s 3 1+γ*s 2 1+η*s 1 1 = 0
  row₄ : s 4 2+2*γ*s 3 2+(γ^2+2*η)*s 2 2+2*γ*η*s 1 2+η^2*s 0 2 = 0

private theorem expand_one (hq : Quotient B E T) (i : ℕ) :
    D₂ B E*test B E T i 1 =
      basis B E (i+2)+C (gamma B E)*basis B E (i+1)+C (eta B E)*basis B E i := by
  unfold test basis
  rw [pow_one,mul_left_comm,hq]
  ring

private theorem expand_two (hq : Quotient B E T) :
    D₂ B E*(D₂ B E*test B E T 0 2) =
      basis B E 4+C (2*gamma B E)*basis B E 3+C (gamma B E^2+2*eta B E)*basis B E 2+
        C (2*gamma B E*eta B E)*basis B E 1+C (eta B E^2)*basis B E 0 := by
  unfold test basis
  rw [pow_zero,mul_one,← mul_assoc,mul_left_comm,← sq,← mul_pow,hq]
  simp only [map_add,map_pow,map_mul,map_ofNat]
  ring

variable [CharZero K]

theorem Probes.equations (h : Probes B E T P Q)
    (a : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) (hv : Variation P Q z v α c) :
    Equations (score z (B+2*v) E k) (gamma B E) (eta B E) := by
  have h₀ (p q : ℕ) (hp : p ≤ 1) (hq : p+2*q ≤ 4) :=
    hv.zero a.da (h.read p q hp hq) u
  have hm := measured a hk hv B E
  have h₁ (i : ℕ) (hi : i ≤ 1) :=
    (h₀ i 1 hi (by omega)).shift B E
  simp only [zero_add,expand_one h.quotient] at h₁
  constructor
  · exact (hm 0 0 (by decide)).unique a.unit (by simpa [test,basis] using h₀ 0 0 (by decide) (by decide))
  · exact (hm 0 1 (by decide)).unique a.unit (by simpa [test,basis] using h₀ 1 0 (by decide) (by decide))
  · exact (((hm 1 2 (by decide)).add ((hm 1 1 (by decide)).scale _)).add
      ((hm 1 0 (by decide)).scale _)).unique a.unit (h₁ 0 (by decide))
  · exact (((hm 1 3 (by decide)).add ((hm 1 2 (by decide)).scale _)).add
      ((hm 1 1 (by decide)).scale _)).unique a.unit (h₁ 1 (by decide))
  have h₂ := ((h₀ 0 2 (by decide) (by decide)).shift B E).shift B E
  rw [zero_add,one_add_one_eq_two,expand_two h.quotient] at h₂
  exact (((((hm 2 4 (by decide)).add ((hm 2 3 (by decide)).scale _)).add
    ((hm 2 2 (by decide)).scale _)).add ((hm 2 1 (by decide)).scale _)).add
    ((hm 2 0 (by decide)).scale _)).unique a.unit h₂

theorem Equations.five (h : Equations (score z t E k) γ η) :
    Angle.Five (-7*(1+z)) (14-4*z) (k.coeff 6) (k.coeff 7)
      (4*k.coeff 8) (16*k.coeff 9) (64*k.coeff 10) (256*k.coeff 11) t E γ η := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  norm_num [score,high,low] at h₀ h₁ h₂ h₃ h₄
  constructor
  · linear_combination h₀
  · linear_combination h₁
  · unfold Angle.second
    linear_combination (h₂-4*γ*h₁-η*h₀)/4
  · unfold Angle.third Angle.second
    linear_combination (h₃-4*η*h₁)/4
  unfold Angle.fourth Angle.third Angle.second
  linear_combination (h₄-8*γ*η*h₁-η^2*h₀)/4

theorem Probes.obstruction (h : Probes B E T P Q)
    (a : Terminal 2 3 11 2 27 (border P) (border Q) f g u L)
    (hk : Jet 1 2 12 f k) (hv : Variation P Q z v α c) :
    Angle.obstruction z (k.coeff 6) (k.coeff 7) (k.coeff 8)
      (k.coeff 9) (k.coeff 10) (k.coeff 11) = 0 := by
  simpa only [Angle.obstruction,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_sub,neg_mul]
    using (h.equations a hk hv).five.zero

end J2.Mother26.Test
