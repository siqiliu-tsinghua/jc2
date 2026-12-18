module

public import J2.Seven360.Fourth.Diagonal.Rule

/-! # Combining the satellite and its first variation -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


structure Mix (B D A U V : K[X]) : Prop where
  first : X^6 ∣ U-A
  second : X^6 ∣ V-A
  close : X^12 ∣ (B+D)*V-B*A-D*U

theorem mix_constant (A : K[X]) : Mix B D A A A :=
  ⟨by simp,by simp,by rw [show (B+D)*A-B*A-D*A = 0 by ring];simp⟩

theorem Mix.sub (h : Mix B D A U V) (g : Mix B D P Q R) :
    Mix B D (A-P) (U-Q) (V-R) := by
  refine ⟨?_,?_,?_⟩
  · convert dvd_sub h.first g.first using 1;ring
  · convert dvd_sub h.second g.second using 1;ring
  convert dvd_sub h.close g.close using 1;ring

theorem Mix.mul (h : Mix B D A U V) (g : Mix B D P Q R) :
    Mix B D (A*P) (U*Q) (V*R) := by
  refine ⟨?_,?_,?_⟩
  · convert dvd_add (dvd_mul_of_dvd_left h.first Q) (dvd_mul_of_dvd_right g.first A) using 1
    ring
  · convert dvd_add (dvd_mul_of_dvd_left h.second R) (dvd_mul_of_dvd_right g.second A) using 1
    ring
  have h₁ := mul_dvd_mul h.first g.first
  have h₂ := mul_dvd_mul h.second g.second
  rw [← pow_add] at h₁ h₂
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left h.close P) (dvd_mul_of_dvd_right g.close A))
    (dvd_sub (dvd_mul_of_dvd_right h₂ (B+D)) (dvd_mul_of_dvd_right h₁ D)) using 1
  ring

theorem Mix.pow (h : Mix B D A U V) (k : ℕ) : Mix B D (A^k) (U^k) (V^k) := by
  induction k with
  | zero => simp only [pow_zero];exact mix_constant _
  | succ k ih => simp only [pow_succ];exact ih.mul h

theorem Mix.coeff (h : Mix B D A U V) (hk : k ≤ 16) :
    (X^5*(A*B+U*D)).coeff k = (X^5*((B+D)*V)).coeff k := by
  apply sub_eq_zero.mp
  rw [← coeff_sub,← mul_sub]
  refine X_pow_dvd_iff.mp ?_ k (by omega : k < 17)
  rw [show 17 = 5+12 from rfl,pow_add]
  apply mul_dvd_mul (dvd_refl _)
  convert dvd_neg.mpr h.close using 1
  ring

theorem mix (h : (B+D).eval 0 ≠ 0) (L : K[X]) :
    ∃ V, Mix B D L (L+X^6) V ∧ V.eval 0 = L.eval 0 := by
  obtain ⟨R,hr⟩ := inverse_polynomial h 6
  refine ⟨L+X^6*D*R,⟨by simp,?_,?_⟩,by simp⟩
  · rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  rw [show 12 = 6+6 from rfl,pow_add]
  convert mul_dvd_mul (dvd_mul_right (X^6) D) hr using 1
  ring

end Diagonal

end Fourth

end J2.Seven360
