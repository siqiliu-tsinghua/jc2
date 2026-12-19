module

public import J2.Octuple380.Feasible

/-! # Uniqueness of the coefficient tables, including the exceptional nineteenth entry -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD
local notation "δ" => GD.radial
local notation "Φ" => frobenius K 7

theorem radial_raise (h : Agree n U V) (f : K[X]) :
    Agree (n+1) (δ f*U) (δ f*V) := by
  obtain ⟨P,hp⟩ := h
  refine ⟨derivative f*P,?_⟩
  rw [← mul_sub,hp,GD.radial,pow_succ]
  ring

theorem cancel_agree (hf : f.eval 0 = 1) (h : Agree n (f*H) (f*I)) :
    Agree n H I := by
  unfold Agree at *
  rwa [← mul_sub,xpow_cancel (hf ▸ one_ne_zero)] at h

theorem Compatible.recognize [CharP K 7] (h : Compatible f U H)
    (v₀ : V.coeff 0 = 1) (dv : V.natDegree ≤ 19) (hv : Agree 19 (V^3) (f^7))
    (hl : Agree 41 (f*I) (δ f*V)) (hm : 9*V.coeff 19 = I.coeff 19) :
    Compatible f V I := by
  obtain ⟨T,ht,he⟩ := power_diff h.jet.value
    ((coeff_zero_eq_eval_zero V).symm.trans v₀) 3
  have hu : Agree 19 U V := by
    have hh := (show Agree 19 (U^3) (f^7) from h.jet.agree).trans hv.symm
    unfold Agree at *
    rwa [he,xpow_cancel (by
      intro hz; rw [ht,CharP.cast_eq_zero_iff _ 7] at hz; contradiction)] at hh
  have hi : Agree 20 H I := cancel_agree h.jet.base
    (((h.logarithm.lower (by decide : 20 ≤ 41)).trans (radial_raise hu f)).trans
      (hl.symm.lower (by decide)))
  have h₁₉ := hi.coeff (by decide : 19 < 20)
  rw [← h.mark,← hm] at h₁₉
  have hh : U = V := by
    ext i
    rcases lt_trichotomy i 19 with hi|hi|hi
    · exact hu.coeff hi
    · subst i
      exact mul_left_cancel₀ (by
        intro hz; rw [← Nat.cast_ofNat,CharP.cast_eq_zero_iff _ 7] at hz; contradiction) h₁₉
    rw [coeff_eq_zero_of_natDegree_lt (h.du.trans_lt hi),
      coeff_eq_zero_of_natDegree_lt (dv.trans_lt hi)]
  subst V
  exact h.change (cancel_agree h.jet.base (hl.trans h.logarithm.symm))

end J2.Octuple380
