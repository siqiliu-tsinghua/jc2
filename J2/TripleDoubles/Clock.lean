module

public import J2.TripleDoubles.Trace

/-! # The clock of two triples of double roots -/

@[expose] public section
noncomputable section
namespace J2.TripleDoubles
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f S T : K[X]} {a b : K}

def base (a b : K) : K[X] := (X^3-C a)*(X^3-C b)

theorem simple (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) : (base a b).Separable := by
  refine Separable.mul (separable_X_pow_sub_C a (by norm_num) ha)
    (separable_X_pow_sub_C b (by norm_num) hb) ?_
  have ht := sub_ne_zero.mpr hn
  refine ⟨-C (a-b)⁻¹,C (a-b)⁻¹,?_⟩
  have he := congrArg (C : K →+* K[X]) (inv_mul_cancel₀ ht)
  rw [map_mul,map_sub,map_one] at he
  linear_combination he

theorem divide (h : Clock 4 3 f S 1) (hd : f.natDegree = 12) (hf : f = base a b^2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) :
    ∃ T : K[X], T.natDegree = 10 ∧ 5*T*derivative (base a b)-3*base a b*derivative T = 1 := by
  have hu := h.nz
  rw [hf] at hu
  have hm : base a b ≠ 0 := by intro h; simp [h] at hu
  have he := h.eqn
  rw [hf,derivative_pow] at he
  norm_num [map_ofNat] at he
  have hg : 8*S*derivative (base a b)-3*base a b*derivative S = base a b := by
    apply mul_left_cancel₀ hm
    linear_combination he
  have hs : IsCoprime (base a b) (derivative (base a b)) := simple ha hb hn
  have hx : base a b ∣ 8*S := hs.dvd_of_dvd_mul_right ⟨1+3*derivative S,by linear_combination hg⟩
  have hx' := dvd_mul_of_dvd_right hx (C (8:K)⁻¹)
  rw [← mul_assoc,← map_ofNat (C : K →+* K[X]) 8,← map_mul,inv_mul_cancel₀ (by norm_num),
    map_one,one_mul] at hx'
  obtain ⟨T,ht⟩ := hx'
  have hS := h.nonzero
  rw [ht] at hS
  have hdeg : (base a b).natDegree = 6 := by rw [hf,natDegree_pow] at hd; omega
  have hdeg' : S.natDegree = 6+T.natDegree := by
    rw [ht,natDegree_mul hm (right_ne_zero_of_mul hS),hdeg]
  have := h.degree (by omega) (by omega)
  refine ⟨T,by omega,?_⟩
  rw [ht,derivative_mul] at hg
  apply mul_left_cancel₀ hm
  linear_combination hg

theorem position (hd : T.natDegree = 10)
    (h : 5*T*derivative (base a b)-3*base a b*derivative T = 1) :
    (a^2+b^2)^2-5*(a^2+b^2)*(a*b)+13*(a*b)^2 = 0 := by
  have h₀ : T.coeff 10 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega))
  let u := a+b
  let v := a*b
  have he : 30*(X^5*T)-15*(C u*(X^2*T))-
      3*(X^6*derivative T-C u*(X^3*derivative T)+C v*derivative T) = 1 := by
    unfold u v
    rw [base,derivative_mul] at h
    norm_num [map_ofNat] at h
    rw [map_add,map_mul]
    linear_combination h
  have hz (n : ℕ) (hn : 10 < n) : T.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have e₁ := congrArg (fun p : K[X] => p.coeff 3) he
  have e₂ := congrArg (fun p : K[X] => p.coeff 6) he
  have e₃ := congrArg (fun p : K[X] => p.coeff 9) he
  have e₄ := congrArg (fun p : K[X] => p.coeff 12) he
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_one,coeff_C_mul,coeff_X_pow_mul',
    coeff_derivative] at e₁ e₂ e₃ e₄
  norm_num [hz] at e₁ e₂ e₃ e₄
  have h₄ : 3*T.coeff 7 = -5*u*T.coeff 10 := by linear_combination e₄/3
  have h₃ : 9*T.coeff 4 = (5*u^2+15*v)*T.coeff 10 := by
    linear_combination e₃/2-u*h₄
  have h₂ : 81*T.coeff 1 = (5*u^3-90*u*v)*T.coeff 10 := by
    linear_combination 3*e₂+u*h₃+21*v*h₄
  have hw : (u^4-9*u^2*v+27*v^2)*T.coeff 10 = 0 := by
    linear_combination (-27/20)*e₁-u/5*h₂-9*v/5*h₃
  unfold u v at hw
  linear_combination (mul_eq_zero.mp hw).resolve_right h₀

end J2.TripleDoubles
