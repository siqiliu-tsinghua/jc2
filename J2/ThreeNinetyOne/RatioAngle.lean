module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic
public import J2.GD.Jet.Truncate

/-! # The first coefficient of the terminal square root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Ratio
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R : Plane K} {A B S f g : K[X]} {z a J v : K} {i j : ℕ}

omit [IsAlgClosed K] in
theorem no_gap (t : GD.Terminal 2 13 7 13 8 A B f g a J)
    (hJ : J ≠ 0) (hz : z ≠ 0)
    (hS : S.degree < 84) (hs : S.coeff 83 = 0) (hd : A^6 ∣ C z*X^5*B-S) : False := by
  have hv : A^6 ∣ X^5*B^1-C z⁻¹*S := by
    rw [pow_one,show X^5*B-C z⁻¹*S = C z⁻¹*(C z*X^5*B-S) by
      rw [mul_sub,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨u,hu,_⟩ := GD.jet_truncate (f := f) 1 (by decide : 0 < 2) (by decide : 0 < 2)
    (by rw [← coeff_zero_eq_eval_zero,t.small.base])
  have h₁ := t.missing (j := 6) (p := 1) (d := 1) (w := 5)
    (by decide) (by decide) (by decide) rfl rfl
    (by rw [degree_C_mul (inv_ne_zero hz)]; exact hS)
    (by rw [coeff_C_mul,show 6*(2*7)-1 = 83 by decide,hs,mul_zero]) hv hu
  have h₂ := hu.first_coeff (by decide)
  norm_num [h₁] at h₂
  have h₃ := congrArg (fun p : K[X] => p.coeff 13) t.small.eqn
  rw [coeff_reflect,revAt_le (by decide),coeff_C_mul,coeff_expand (by decide),
    ite_eq_left (by decide),show 13/13 = 1 by decide,← h₂,mul_zero] at h₃
  have ht := congrArg (fun p : K[X] => p.coeff 0) t.eqn
  have ha := t.first 0 (by decide) (by decide)
  change A.coeff 1 = 0 at h₃
  simp [coeff_derivative,ha,h₃] at ht
  exact hJ ht.symm

end J2.ThreeNinetyOne.Ratio
