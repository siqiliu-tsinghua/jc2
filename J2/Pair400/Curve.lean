module

public import J2.Pair400.Normalize
public import J2.Residue.Lead
public import J2.TwoRoots.Denominator

/-! # 同时提升横坐标和纵坐标的五阶近似 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open GD

theorem raise (h : Agree n f g) : Agree (n+1) (X*f) (X*g) := by
  unfold Agree
  rw [← mul_sub,pow_succ']
  exact mul_dvd_mul_left _ h

theorem inside (h : Agree n f g) (p : K[X]) :
    Agree n (p.comp f) (p.comp g) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hu hv => rw [add_comp,add_comp]; exact hu.add hv
  | monomial i c =>
    simp only [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp]
    exact (Agree.refl _).mul (h.pow i)

def aim (d : K) (p U E : K[X]) := (1-U)*C d⁻¹*p.comp E

theorem aim_congr (h : Agree n f g) (k : Agree n p q) (d : K) (A : K[X]) :
    Agree n (aim d A f p) (aim d A g q) :=
  (((Agree.refl _).sub h).mul (Agree.refl _)).mul (inside k _)

theorem approach (d : K) (p : K[X]) (n : ℕ) :
    ∃ D E : K[X], Agree n E (X*D^2*(E-C d)) ∧ Agree n D (aim d p (X*D^2) E) := by
  induction n with
  | zero => exact ⟨0,0,by simp [Agree],by simp [Agree]⟩
  | succ n ih =>
    obtain ⟨D,E,he,hd⟩ := ih
    let E' := X*D^2*(E-C d)
    let D' := aim d p (X*D^2) E'
    have ha : Agree n D D' := hd.trans (aim_congr (Agree.refl _) he _ _)
    have hb : Agree (n+1) E' (X*D'^2*(E'-C d)) := by
      have hh := raise ((ha.pow 2).mul (he.sub (Agree.refl (C d))))
      rw [← mul_assoc X,← mul_assoc X (D'^2)] at hh
      exact hh
    exact ⟨D',_,hb,aim_congr (raise (ha.pow 2)) (Agree.refl E') _ _⟩

theorem approach_zero {D E : K[X]} (he : Agree 5 E (X*D^2*(E-C d)))
    (hd : Agree 5 D (aim d p (X*D^2) E)) : D.eval 0 = p.eval 0/d := by
  have he₀ := he.coeff (show 0 < 5 by decide)
  have hd₀ := hd.coeff (show 0 < 5 by decide)
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at he₀ hd₀
  simp at he₀
  simp [aim,he₀,eval_comp,div_eq_mul_inv,mul_comm] at hd₀ ⊢
  exact hd₀
end J2.Pair400
