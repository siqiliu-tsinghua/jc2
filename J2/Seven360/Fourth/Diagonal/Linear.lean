module

public import J2.Seven360.Fourth.Diagonal.Rule

/-! # Two linear diagonals with a common six-term initial expansion -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


variable {D' : Type*} [CommRing D'] {φ : K[X] → D'} {κ : K →+* D'}
    {p q r s u v : D'}

variable {ψ : K[X] → D'}

theorem Rule.linear (h : Rule φ κ A 1 p) (hn : p^n = 0) (H : K[X]) :
    ∃ r, ∀ Q, φ (H*Q) = r*φ Q := by
  suffices ∀ k : ℕ, ∃ (r : D') (P : K[X]), ∀ Q, φ (H*Q) = r*φ Q+p^k*φ (P*Q) by
    obtain ⟨r,P,e⟩ := this n
    exact ⟨r,fun Q => by rw [e,hn,zero_mul,add_zero]⟩
  intro k
  induction k with
  | zero => exact ⟨0,H,fun Q => by simp⟩
  | succ k ih =>
    obtain ⟨r,P,e⟩ := ih
    obtain ⟨B,hb⟩ := split_one P
    refine ⟨r+p^k*κ (P.eval 0),A*B,fun Q => ?_⟩
    have hh := h.step (B*Q)
    rw [pow_one,← mul_assoc A] at hh
    rw [e,show P*Q = C (P.eval 0)*Q+X*(B*Q) by rw [← mul_assoc,← add_mul,← hb],
      h.sum,h.scalar,hh]
    ring

theorem linear_step (h : Rule φ κ A 1 p) (hb : H = C a+X*B)
    (e : ∀ Q, φ (A*B*Q) = r*φ Q) (Q : K[X]) :
    φ (H*Q) = (κ a+p*r)*φ Q := by
  have hh := h.step (B*Q)
  rw [pow_one,← mul_assoc A,e] at hh
  rw [hb,add_mul,mul_assoc X,h.sum,h.scalar,hh]; ring

theorem Rule.similar (h : Rule φ κ A 1 p) (g : Rule ψ κ B 1 p) (hn : p^n = 0)
    (hb : X^k ∣ A-B) (hw : X^k ∣ H-G) :
    ∃ r s, p^k ∣ r-s ∧ (∀ Q, φ (H*Q) = r*φ Q) ∧ ∀ Q, ψ (G*Q) = s*ψ Q := by
  induction k generalizing H G with
  | zero =>
    obtain ⟨r,hr⟩ := h.linear hn H
    obtain ⟨s,hs⟩ := g.linear hn G
    exact ⟨r,s,by simp,hr,hs⟩
  | succ k ih =>
    obtain ⟨U,hu⟩ := split_one H
    obtain ⟨V,hv⟩ := split_one G
    have he := X_pow_dvd_iff.mp hw 0 (by omega)
    rw [coeff_zero_eq_eval_zero,eval_sub,sub_eq_zero] at he
    rw [← he] at hv
    have hd : X^k ∣ U-V := by
      rw [pow_succ',show H-G = X*(U-V) by rw [hu,hv];ring] at hw
      exact (mul_dvd_mul_iff_left X_ne_zero).mp hw
    have hl := (pow_dvd_pow X (by omega : k ≤ k+1)).trans hb
    obtain ⟨r,s,hr,hs,ht⟩ := ih hl (H := A*U) (G := B*V) (by
      rw [show A*U-B*V = (A-B)*U+B*(U-V) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hl _) (dvd_mul_of_dvd_right hd _))
    refine ⟨_,_,?_,linear_step h hu hs,linear_step g hv ht⟩
    rw [add_sub_add_left_eq_sub,← mul_sub,pow_succ']
    exact mul_dvd_mul (dvd_refl _) hr

end Diagonal

end Fourth

end J2.Seven360
