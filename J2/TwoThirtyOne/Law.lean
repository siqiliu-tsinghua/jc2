module

public import J2.GD.TerminalValue
public import J2.GD.Jet.Quadratic

/-! # Fifth-power amplitude at the terminal (5,7) corner -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B R f g : Polynomial K} {u v J : K}

private theorem step (h : Jet 7 2 5 f g) (hf : f.natDegree ≤ 1) (i : ℕ) :
    (theta 7 2 f g).coeff (i+1) =
      (7-2*(i:K))*f.coeff 1*g.coeff i - 2*(i+1:K)*g.coeff (i+1) := by
  rw [theta_recurrence 7 2 g h.base,Finset.sum_eq_single 0]
  · simp
    ring_nf
    simp
  · intro k _ hk
    rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < k+1 by omega),mul_zero,zero_mul]
  · simp

private theorem fifth (h : Jet 7 2 5 f g) (hf : f.natDegree ≤ 1) (hg : g.natDegree ≤ 4)
    (ht : theta 7 2 f g = C J * X^5) : 128*J + 35*(f.coeff 1)^5 = 0 := by
  have h₁ := step h hf 0
  have h₂ := step h hf 1
  have h₃ := step h hf 2
  have h₄ := step h hf 3
  have h₅ := step h hf 4
  have hv : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have hw : g.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [ht,coeff_C_mul_X_pow,hv,hw] at h₁ h₂ h₃ h₄ h₅
  have he : 128*g.coeff 4 = 35*f.coeff 1^4 := by
    linear_combination 5*(f.coeff 1)^3*h₁ + 2*(f.coeff 1)^2*h₂ +
      (8/3)*(f.coeff 1)*h₃ + 16*h₄
  linear_combination 128*h₅ - f.coeff 1*he

theorem fourth_law (h : EndForm 2 7 4 7 A B u (7*J)) (hn : J ≠ 0)
    (hd : R.degree < 24) (hr : R.coeff 23 = v*(A^3).coeff 24)
    (hdiv : A^3 ∣ X^2*B-R) : 4*J+35*u^4*v^5 = 0 := by
  obtain ⟨f,g,ht⟩ := h.compress (q := 5) (by norm_num [hn]) (by decide)
    (by decide) (by decide) rfl
  have hu := ht.unit
  have hθ := ht.small.bracket ht.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    ht.bp ht.da.le ht.db.le rfl (s := 5) rfl h.eqn
  have hz := fifth ht.jet (by have := ht.small.low; omega) (by have := ht.large.low; omega) hθ
  obtain ⟨l,hl⟩ := jet_exists 1 2 (by decide : 0 < 2) ht.jet.base
  have hv := ht.coefficient (p := 1) (j := 3) (e := 1) (w := 2) (d := 1)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by rwa [pow_one]) hl
  have hh := hl.first_coeff (by decide)
  norm_num at hh hv hz
  have he : 2*v = u*f.coeff 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hu)
    linear_combination -2*hv+u^7*hh
  field_simp at hz
  have hp := congrArg (fun x : K => x^5) he
  linear_combination hz/32 + 35*u^4/32*hp

/-- Ordinary residue of B/A at the same terminal point.
The third jet of exponent 5/2 is enough. -/
theorem ordinary_law (h : EndForm 2 7 4 7 A B u (7*J)) (hn : J ≠ 0)
    (hd : R.degree < 8) (hr : R.coeff 7 = v*A.coeff 8)
    (hdiv : A ∣ B-R) : 50*J^3+343*u^2*v^5 = 0 := by
  obtain ⟨f,g,ht⟩ := h.compress (q := 5) (by norm_num [hn]) (by decide)
    (by decide) (by decide) rfl
  have hu := ht.unit
  have hf : f.natDegree ≤ 1 := by have := ht.small.low; omega
  have hθ := ht.small.bracket ht.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    ht.bp ht.da.le ht.db.le rfl (s := 5) rfl h.eqn
  have hz := fifth ht.jet hf (by have := ht.large.low; omega) hθ
  obtain ⟨l,hl⟩ := jet_exists 5 4 (by decide : 0 < 2) ht.jet.base
  have hv := ht.coefficient (p := 1) (j := 1) (e := 5) (w := 0) (d := 3)
    (by decide) (by decide) (by decide) rfl rfl hd (by rwa [pow_one]) (by simpa) hl
  have h₁ := hl.first_coeff (by decide)
  have h₂ := hl.quadratic (by omega) 0 (by decide)
  have h₃ := hl.quadratic (by omega) 1 (by decide)
  have hh : f.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [hh] at h₁ h₂ h₃ hv hz
  have he : 16*v = 5*u^5*f.coeff 1^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    linear_combination -16*hv+u^7*(f.coeff 1^2*h₁+(2/3)*f.coeff 1*h₂+(8/3)*h₃)
  field_simp at hz
  have hp := congrArg (fun x : K => x^5) he
  have hq : 128*J = -35*f.coeff 1^5*u^9 := by linear_combination hz
  have hq' := congrArg (fun x : K => x^3) hq
  linear_combination (25/1048576)*hq' + (343/1048576)*u^2*hp

end J2.TwoThirtyOne
