module

public import J2.Seven360.Cert.Series

/-! # Series division by powers of X -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
open Polynomial Check.Packed

namespace Series

variable {K : Type*} [Field K] {x t z y : K} {f : K[X]} {xs : Series}

theorem split_ok (h : Holds x t z y xs f) (n : ℕ) :
    ∃ g r : K[X], Holds x t z y (xs.drop n) g ∧ r+X^n*g = f ∧ r.degree < (n : WithBot ℕ) := by
  induction n generalizing xs f with
  | zero => exact ⟨f,0,by simpa using h,by simp,by simp⟩
  | succ n ih =>
    cases h with
    | nil => exact ⟨0,0,by simp; exact .nil,by simp,by simp⟩
    | @cons a u xs f _ hp =>
      obtain ⟨g,r,hg,he,hd⟩ := ih hp
      refine ⟨g,C u+X*r,?_,?_,?_⟩
      · simpa using hg
      · rw [← he,pow_succ']
        ring
      rw [degree_lt_iff_coeff_zero] at hd ⊢
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        rw [coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul,hd _ (by omega)]

theorem Holds.drop (h : Holds x t z y xs f) (n : ℕ) :
    Holds x t z y (xs.drop n) (f /ₘ X^n) := by
  obtain ⟨g,r,hg,he,hd⟩ := split_ok h n
  rw [(div_modByMonic_unique g r (monic_X_pow n) ⟨he, by rw [degree_X_pow]; exact hd⟩).1]
  exact hg

end Series

end J2.Seven360.Cert
