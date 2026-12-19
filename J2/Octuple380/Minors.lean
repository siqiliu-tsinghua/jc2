module

public import J2.Octuple380.Third

/-! # The three homogeneous obstructions independent of the last free coefficient -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open GD

def tail (U H : K[X]) := 9*U^2-U*H

def minors (x y z b p q r e l : K) : Prop :=
  x*rowTwo x b p q e = 2*y*rowOne b p ∧
  x*rowThree x y b p q r e l = 9*z*rowOne b p ∧
  2*y*rowThree x y b p q r e l = 9*z*rowTwo x b p q e

structure Compatible (f U H : K[X]) : Prop where
  jet : Jet 7 3 19 f U
  du : U.natDegree ≤ 19
  logarithm : Agree 41 (f*H) (GD.radial f*U)
  mark : 9*U.coeff 19 = H.coeff 19
  vanish : minors (f.coeff 1) (f.coeff 2) (f.coeff 3) (U.coeff 19)
    (U.coeff 19^2-(tail U H).coeff 38) (-(tail U H).coeff 39) (-(tail U H).coeff 40)
    (-H.coeff 20) (-H.coeff 21-f.coeff 1*H.coeff 20)

variable [CharZero K]

theorem Reverse.compatible (h : Reverse f g U B W S V a b J) : ∃ H, Compatible f U H := by
  obtain ⟨H,R,hh⟩ := divided h.f0 (GD.radial f*U) 41
  obtain ⟨hm,he,hl⟩ := h.read_first hh
  obtain ⟨P,hp,hv⟩ := h.series hh
  obtain ⟨t,h₁,h₂,h₃⟩ := h.shared hp
  refine ⟨H,h.jet,h.du,⟨R,by rw [hh]; ring⟩,by rw [h.u19,hm],?_⟩
  have ht (i : ℕ) : V.coeff (i+37)-(tail U H).coeff (i+37) = P.coeff i := by
    rw [← coeff_sub,tail,hv,coeff_X_pow_mul]
  have hp₁ := ht 1
  have hp₂ := ht 2
  have hp₃ := ht 3
  norm_num [h.v38,h.v39,coeff_eq_zero_of_natDegree_lt
    (show V.natDegree < 40 from Nat.lt_succ_of_le h.dv)] at hp₁ hp₂ hp₃
  rw [h.u19,hp₁,hp₂,hp₃,← he,← hl,minors,← h₁,← h₂,← h₃]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem System.obstruction (h : System A D B I W H J a b) :
    ∃ (f g U H : K[X]) (k : K), f.coeff 0 = 1 ∧ g.coeff 0 = 1 ∧
      f.natDegree ≤ 8 ∧ g.natDegree ≤ 13 ∧ k ≠ 0 ∧
      GD.theta 5 3 f g = C k*X^21 ∧ Compatible f U H := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn⟩ := h.normal
  have hr := hn.reverse
  obtain ⟨_,hh⟩ := hr.compatible
  exact ⟨_,_,_,_,_,hr.f0,hr.g0,hr.df,hr.dg,hr.jn,hr.angle,hh⟩

end J2.Octuple380
