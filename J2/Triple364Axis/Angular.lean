module

public import J2.GD.TerminalValue
public import J2.GD.Jet.Quadratic
public import J2.FivePairs.Angular

/-! # The fourfold invariant at a simple zero of the test polynomial -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

open GD

def ratio (u v J : K) := (3*v)^9*u^5/J^2

set_option maxHeartbeats 2000000 in
theorem scalars (h : Terminal 3 4 4 3 9 A B f g u (3*J)) (hj : J ≠ 0) :
    J = u^7*(f.coeff 4*g.coeff 5) ∧
      TwoHundred.Scalars (f.coeff 1) (f.coeff 2) (f.coeff 3) (f.coeff 4)
        (g.coeff 1) (g.coeff 2) (g.coeff 3) (g.coeff 4) (g.coeff 5) := by
  have hu := h.unit
  have he := h.small.bracket h.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    h.bp h.da.le h.db.le (m := 4) (n := 3) (s := 9) rfl rfl h.eqn
  have hf (i : ℕ) (hi : 4 < i) : f.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := h.small.low; omega)
  have hg (i : ℕ) (hi : 5 < i) : g.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := h.large.low; omega)
  have h₀ : g.coeff 0 = 1 := h.large.base
  have e1 := h.jet.recurrence 1 (by decide)
  have e2 := h.jet.recurrence 2 (by decide)
  have e3 := h.jet.recurrence 3 (by decide)
  have e4 := h.jet.recurrence 4 (by decide)
  have e5 := h.jet.recurrence 5 (by decide)
  have e6 := h.jet.recurrence 6 (by decide)
  have e7 := h.jet.recurrence 7 (by decide)
  have e8 := h.jet.recurrence 8 (by decide)
  have e9 := GD.theta_recurrence 4 3 g h.jet.base 9
  rw [he,coeff_C_mul,coeff_X_pow_self,mul_one] at e9
  norm_num [Finset.sum_range_succ,hf,hg,h₀] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  have hr : J = u^7*(f.coeff 4*g.coeff 5) := by
    field_simp at e9
    linear_combination e9
  exact ⟨hr,by linear_combination -e1,by linear_combination -e2,
    by linear_combination -e3,by linear_combination -e4,by linear_combination -e5,
    by linear_combination -e6,by linear_combination -e7/7,by linear_combination -e8,
    right_ne_zero_of_mul (hr.symm.trans_ne hj)⟩

theorem angle (h : EndForm 3 4 4 3 A B u (3*J)) (hj : J ≠ 0)
    (hd : T.degree < 12) (hr : T.coeff 11 = v*A.coeff 12)
    (ht : A ∣ X*B-T) :
    ∃ p e d t : K, FivePairs.AngleData p e d t ∧ ratio u v J = e^9/(d*t)^2 := by
  obtain ⟨f,g,hf⟩ := h.compress (by norm_num [hj]) (by decide) (by decide) (by decide)
    (q := 9) rfl
  obtain ⟨hs,ht'⟩ := scalars hf hj
  obtain ⟨p,e,d,t,l,ha,hl,hh,h₁,h₂,_⟩ := FivePairs.normalize_full ht'
  obtain ⟨m,hm⟩ := GD.jet_exists 1 3 (by decide : 0 < 3) hf.jet.base
  have hv := hf.coefficient (p := 1) (j := 1) (d := 2) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd (v := v) (by simpa using hr) (by simpa using ht) hm
  have hu := hf.unit
  have he : 3*v = u*l^2*e := by
    have e₁ := hm.first_coeff (by decide)
    have e₂ := hm.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,coeff_zero_eq_eval_zero,hm.value,h₁,h₂] at e₁ e₂ hv
    apply mul_left_cancel₀ (pow_ne_zero 3 hu)
    linear_combination -3*hv+u^4/2*e₂-u^4*l*p*e₁
  refine ⟨p,e,d,t,ha,?_⟩
  rw [ratio,he,hs,hh]
  have := ha.last
  field_simp

end J2.Triple364Axis
