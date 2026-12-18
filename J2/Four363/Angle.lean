module

public import J2.GD.TerminalValue
public import J2.GD.Jet.Quadratic

/-! # A fifth power identity for the quadratic test at a fourfold point -/

@[expose] public section
noncomputable section
namespace J2.Four363
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}

theorem angle (h : EndForm 3 11 4 11 A B u (11*J)) (hn : J ≠ 0)
    (hd : T.degree < 36) (hr : T.coeff 35 = v*(A^3).coeff 36)
    (ht : A^3 ∣ X^2*B-T) : 55*v^5*u^4 = -16*J := by
  obtain ⟨f,g,t⟩ := h.compress (by norm_num [hn]) (by decide) (by decide) (by decide)
    (q := 5) rfl
  have hu := t.unit
  have he := t.small.bracket t.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    t.bp h.da.le h.db.le (m := 11) (n := 3) (s := 5) rfl rfl h.eqn
  obtain ⟨l,hl⟩ := GD.jet_exists 2 2 (by decide : 0 < 3) t.jet.base
  have hv := t.coefficient (p := 1) (j := 3) (d := 1) (w := 2) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using ht) hl
  have ha : 3*v = 2*u^2*f.coeff 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 9 hu)
    linear_combination u^11*(hl.first_coeff (by decide))-3*hv
  have ed : f.natDegree ≤ 1 := by have := t.small.low; omega
  have eg : g.natDegree ≤ 4 := by have := t.large.low; omega
  have hf (i : ℕ) (hi : 1 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (ed.trans_lt hi)
  have e₁ := t.jet.first_coeff (by decide)
  have e₂ := t.jet.recurrence 2 (by decide)
  have e₃ := t.jet.recurrence 3 (by decide)
  have e₄ := t.jet.recurrence 4 (by decide)
  have e₅ := GD.theta_recurrence 11 3 g t.jet.base 5
  rw [he,coeff_C_mul,coeff_X_pow_self,mul_one,coeff_eq_zero_of_natDegree_lt
    (by omega : g.natDegree < 5)] at e₅
  norm_num [Finset.sum_range_succ,hf] at e₁ e₂ e₃ e₄ e₅
  have hg : 243*g.coeff 4 = 110*(f.coeff 1)^4 := by
    linear_combination 10*(f.coeff 1)^3*e₁ + (45/12)*(f.coeff 1)^2*e₂ +
      (9/2)*f.coeff 1*e₃ + (81/4)*e₄
  field_simp at e₅
  rw [show 55*v^5*u^4 = (55/243)*(3*v)^5*u^4 by ring,ha]
  linear_combination 16*e₅ - (16/243)*u^14*f.coeff 1*hg

end J2.Four363
