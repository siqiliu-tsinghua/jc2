module

public import J2.HundredEight.FourTerminal

/-! # Coefficient equations for the terminal pair of degrees six and nine -/

@[expose] public section
noncomputable section
namespace J2.OneFifty
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem parameters {a b c d e f g : K} (hc : c ≠ 0)
    (h₂ : -4*b*g+6*c*f = 0) (h₄ : -20*a*g+10*c*e = 0)
    (h₆ : -12*a*f+4*b*e+14*c*d-16*g = 0)
    (h₈ : -4*a*e+8*b*d+18*c-12*f = 0)
    (h₁₀ : 4*a*d+12*b-8*e = 0) (h₁₂ : 12*a-4*d = 0) :
    a ≠ 0 ∧ 2*b = 5*a^2 ∧ 4*c = 3*a^3 ∧ d = 3*a ∧ 4*e = 21*a^2 ∧
      8*f = 35*a^3 ∧ 32*g = 63*a^4 := by
  have hd : d = 3*a := by linear_combination -1/4*h₁₂
  subst d
  have he : e = 3*(a^2+b)/2 := by linear_combination -1/8*h₁₀
  subst e
  have hf : f = -(a^3-3*a*b-3*c)/2 := by linear_combination -1/12*h₈
  subst f
  have hg : g = 3*((a^2-b)^2+4*a*c)/8 := by linear_combination -1/16*h₆
  subst g
  have h : b*(a^2-b)^2+2*a*c*(a^2-b)-6*c^2 = 0 := by linear_combination -2/3*h₂
  have hn : a^2-b ≠ 0 := by
    intro he
    rw [he] at h
    exact (pow_ne_zero 2 hc) (by linear_combination -1/6*h)
  have he' : a*(a^2-b)+2*c = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -2/15*h₄
  have hc' : c = -a*(a^2-b)/2 := by linear_combination 1/2*he'
  subst c
  have hb : b = 5*a^2/2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination h
  subst b
  have ha : a ≠ 0 := fun hz => hc (by rw [hz]; ring)
  exact ⟨ha,by ring,by ring,by ring,by ring,by ring,by ring⟩

structure Shape (A B : Polynomial K) : Prop where
  ma : A.Monic
  mb : B.Monic
  da : A.natDegree = 6
  db : B.natDegree = 9
  even : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → A.coeff i = 0
  odd : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 9 → B.coeff i = 0
  jac : ∃ J : K, J ≠ 0 ∧ 2*A*derivative B-3*derivative A*B = C J

variable {A B : Polynomial K}

set_option maxHeartbeats 1100000 in
theorem Shape.coefficients (h : Shape A B) :
    ∃ a : K, a ≠ 0 ∧ A.coeff 4 = 2*a ∧ 2*A.coeff 2 = 5*a^2 ∧ 4*A.coeff 0 = 3*a^3 ∧
      B.coeff 7 = 3*a ∧ 4*B.coeff 5 = 21*a^2 ∧ 8*B.coeff 3 = 35*a^3 ∧
      32*B.coeff 1 = 63*a^4 := by
  obtain ⟨J,hn,hj⟩ := h.jac
  have h₆ : A.coeff 6 = 1 := h.da ▸ h.ma.coeff_natDegree
  have h₉ : B.coeff 9 = 1 := h.db ▸ h.mb.coeff_natDegree
  let a := A.coeff 4/2
  have ha : A.coeff 4 = 2*a := by unfold a; ring
  rw [mul_assoc,mul_assoc (3:Polynomial K)] at hj
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) hj
  have e₂ := congrArg (fun p : Polynomial K => p.coeff 2) hj
  have e₄ := congrArg (fun p : Polynomial K => p.coeff 4) hj
  have e₆ := congrArg (fun p : Polynomial K => p.coeff 6) hj
  have e₈ := congrArg (fun p : Polynomial K => p.coeff 8) hj
  have e₁₀ := congrArg (fun p : Polynomial K => p.coeff 10) hj
  have e₁₂ := congrArg (fun p : Polynomial K => p.coeff 12) hj
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₂ e₄ e₆ e₈ e₁₀ e₁₂
  norm_num at e₀ e₂ e₄ e₆ e₈ e₁₀ e₁₂
  simp (disch := decide) only [h.even,h.odd,h₆,h₉,ha,mul_zero,zero_mul,add_zero,zero_add,
    sub_zero,one_mul,mul_one] at e₀ e₂ e₄ e₆ e₈ e₁₀ e₁₂
  have hc : A.coeff 0 ≠ 0 := fun hz => hn (by simpa [hz] using e₀.symm)
  obtain ⟨hn',rest⟩ := parameters (a := a) (b := A.coeff 2) (d := B.coeff 7)
    (e := B.coeff 5) (f := B.coeff 3) (g := B.coeff 1) hc
    (by linear_combination e₂) (by linear_combination e₄)
    (by linear_combination e₆) (by linear_combination e₈)
    (by linear_combination e₁₀) (by linear_combination e₁₂)
  exact ⟨a,hn',ha,rest⟩

end J2.OneFifty
