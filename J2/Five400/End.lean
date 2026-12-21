module

public import J2.Five400.Cross
public import J2.FourHundred.Table

/-! # Exclusion of the five terminal triples in degree four hundred -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


private theorem impossible (ha : a ≠ 0) (he : e ≠ 0) (hJ : J ≠ 0)
    (hh : C e*p*(4*p-5*(X+C a)*derivative p) = C J*X^2) : False := by
  have hn := mul_ne_zero (C_ne_zero.mpr hJ) (pow_ne_zero 2 X_ne_zero)
  have hp := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hh.trans_ne hn)).1).2
  have hroot (z : K) (hz : z ≠ 0) : p.eval z ≠ 0 := by
    intro hx
    have ht := congrArg (eval z) hh
    simp [hx,hJ,hz] at ht
  have hv := pure_at_zero hp hroot
  have hl := leadingCoeff_ne_zero.mpr hp
  have hd : p.natDegree ≤ 2 := by
    have hv : p ∣ C J*X^2 := hh ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    simpa only [natDegree_C_mul hJ,natDegree_X_pow] using natDegree_le_of_dvd hv hn
  interval_cases hm : p.natDegree
  · rw [pow_zero,mul_one] at hv
    have ht := congrArg (eval 0) hh
    rw [hv] at ht
    simp [derivative_C,he,hl] at ht
  · rw [pow_one] at hv
    rw [hv,derivative_C_mul,derivative_X,mul_one] at hh
    have ht : C e*C p.leadingCoeff*(4*(C p.leadingCoeff*X)-5*(X+C a)*C p.leadingCoeff) =
        C J*X := by
      apply mul_left_cancel₀ (X_ne_zero (R := K))
      linear_combination hh
    have hv' := congrArg (eval 0) ht
    simp [he,ha,hl] at hv'
  · rw [hv,derivative_C_mul,derivative_X_pow] at hh
    have ht : C e*C p.leadingCoeff*(4*(C p.leadingCoeff*X^2)-
        5*(X+C a)*(C p.leadingCoeff*(2*X))) = C J := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
      norm_num [map_ofNat] at hh
      linear_combination hh
    have hv' := congrArg (eval 0) ht
    simp at hv'
    exact hJ hv'.symm

theorem Physical.false (h : Physical H T F J e) : False := by
  obtain ⟨n,p,R,hR⟩ := restrict_curve F H
  obtain ⟨hf,hp⟩ := pure_restriction h.jn h.en h.degree (h.restriction hR)
  have hn := ne_zero_of_natDegree_gt (show 0 < F.natDegree by rw [h.degree]; decide)
  rw [hf,hp] at hR
  rw [hf] at h
  obtain ⟨W,hW⟩ := chart_factor hR
  exact impossible (leadingCoeff_ne_zero.mpr hn) h.en h.jn (h.corner hW)

end J2.Five400

namespace J2.FourHundred

theorem track1 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (g : Routed P Q H z 3 4 80 20 12 4 4 1 4 3 3
      ⟨80,20,[(⟨80,20,17,4,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,scene⟩ := Five400.input g
  obtain ⟨_,_,atlas⟩ := scene.atlas
  obtain ⟨_,_,fit⟩ := atlas.align
  obtain ⟨_,_,_,_,_,h⟩ := fit.physical
  exact h.false

end J2.FourHundred
