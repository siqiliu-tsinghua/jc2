module

public import J2.ThreeNinetyOne.Eleven.Divided

/-! # Retaining the source after division by seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


/-- q is the coefficient of the divided derivative after removing the
homogeneous solution and normalizing the source to one. -/
structure Visible (h T q w : K[X]) (a : K) : Prop where
  eqn : Agree 12 (h*q-GD.radial h*w) T
  rel : ∀ i : ℕ, ((i:K)+37)*w.coeff i = 7*q.coeff i
  tail : ∀ i : ℕ, q.coeff (i+2) = a*((7:K)⁻¹*(h^6*GD.radial h).coeff (39+i))

theorem Response.visible [CharZero K] (hr : Response 7 37 38 h r s T J) (hj : J ≠ 0)
    (h₀ : h.coeff 0 = 1) : ∃ q w a, Visible h T q w a := by
  let δ := r.coeff 0
  let P := C J⁻¹*(r-C δ*h^7)
  let Q := C J⁻¹*(s-C δ*(h^6*GD.radial h))
  have hp : GD.radial P = 7*Q := by
    have ht := hr.deriv
    dsimp only [P,Q]
    norm_num [GD.radial,derivative_C_mul,derivative_pow] at ht ⊢
    simp only [map_ofNat] at ht ⊢
    linear_combination C J⁻¹*ht
  have hl := hr.low
  rw [h₀,one_pow,map_one,one_mul] at hl
  obtain ⟨w,hw⟩ := (show X^37 ∣ P from dvd_mul_of_dvd_right hl _)
  have hq : X^37 ∣ Q := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have he := congrArg (fun u : K[X] => u.coeff i) hp
    rw [radial_coeff,X_pow_dvd_iff.mp (show X^37 ∣ P from ⟨w,hw⟩) i hi,mul_zero,
      ← map_ofNat C 7,coeff_C_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  obtain ⟨q,hq⟩ := hq
  refine ⟨q,w,-J⁻¹*δ*7,?_,?_,?_⟩
  · have he : Agree 49 (h*Q-GD.radial h*P) (X^37*T) := by
      have he' := (Agree.refl (C J⁻¹)).mul hr.equation
      rw [← mul_assoc (C J⁻¹),← mul_assoc,← map_mul,inv_mul_cancel₀ hj,map_one,one_mul] at he'
      rw [show h*Q-GD.radial h*P = C J⁻¹*(h*s-GD.radial h*r) by unfold P Q; ring]
      exact he'
    rw [hw,hq,Agree,show h*(X^37*q)-GD.radial h*(X^37*w)-X^37*T =
      X^37*(h*q-GD.radial h*w-T) by ring,show 49 = 37+12 by decide,pow_add] at he
    have hu : Agree 12 (h*q-GD.radial h*w) T :=
      (mul_dvd_mul_iff_left (pow_ne_zero 37 (X_ne_zero (R:=K)))).mp he
    exact hu
  · intro i
    have he := congrArg (fun u : K[X] => u.coeff (i+37)) hp
    rw [radial_coeff,hw,coeff_X_pow_mul,hq,← map_ofNat C 7,coeff_C_mul,coeff_X_pow_mul] at he
    simpa using he
  · intro i
    have he := congrArg (fun u : K[X] => u.coeff (i+2+37)) hq
    have hz := coeff_eq_zero_of_natDegree_lt
      (show s.natDegree < i+2+37 by have := hr.ds; omega)
    dsimp only [Q] at he
    rw [coeff_C_mul,coeff_sub,hz,coeff_C_mul,coeff_X_pow_mul,
      show i+2+37 = 39+i by omega] at he
    rw [← he]
    ring

end J2.ThreeNinetyOne.Eleven
