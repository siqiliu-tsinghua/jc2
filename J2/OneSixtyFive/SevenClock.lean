module

public import J2.Poles.Five
public import J2.Double.Normalize

/-! # The first two nonzero coefficients at a sevenfold root -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.OneSixtyFive.Seven

variable {K : Type*} [Field K] {f S : Polynomial K} {q : K}

theorem translated (h : Clock 2 3 f S 1) (a : K) :
    Clock 2 3 (f.comp (X+C a)) (S.comp (X+C a)) 1 := by
  refine ⟨h.pos,h.den,mt (comp_X_add_C_eq_zero_iff (t := a)).mp h.nz,one_ne_zero,?_⟩
  have hh := congrArg (fun A : Polynomial K => A.comp (X+C a)) h.eqn
  simp only [sub_comp,mul_comp,natCast_comp,C_comp] at hh
  simpa [derivative_comp] using hh

variable [CharZero K]

theorem odd (h : Clock 2 3 f S 1) (hd : f.natDegree = 9) (hr : f.rootMultiplicity 0 = 7)
    (he : f = X^7*(X^2+C q)) : False := by
  have hs : S.natDegree ≤ 6 := by
    by_cases hl : 1 < S.natDegree
    · have := h.degree (by omega) hl
      omega
    omega
  have h₁ := (h.at_root (show f.IsRoot 0 by simp [he])).2
  rw [hr,← coeff_zero_eq_eval_zero,coeff_derivative] at h₁
  norm_num at h₁
  have hc := h.at_factor (k := 7) (z := 0) (g := X^2+C q) (by simpa using he)
  simp only [map_zero,sub_zero,map_add,derivative_C,add_zero,derivative_X_pow] at hc
  have ht :
      C (18:K)*(X^2*S)+C (14*q)*S-C (3:K)*(X^3*derivative S)-
        C (3*q)*(X*derivative S) = X^3+C q*X := by
    norm_num [map_mul,map_ofNat] at hc ⊢
    linear_combination hc
  have hg (i : ℕ) : 18*S.coeff (i+1)+14*q*S.coeff (i+3) -
      3*(S.coeff (i+1)*((i:K)+1))-3*q*(S.coeff (i+3)*((i:K)+3)) =
        if i = 0 then 1 else 0 := by
    have hh := congrArg (fun A : Polynomial K => A.coeff (i+3)) ht
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow_mul S 2 (i+1),
      coeff_X_pow_mul (derivative S) 3 i,coeff_X_mul (derivative S) (i+2),coeff_derivative,
      coeff_X_pow,coeff_X,ite_eq_right (by omega : 1 ≠ i+3),mul_zero,add_zero] at hh
    simp only [show i+3 = 3 ↔ i = 0 by omega,show i+2+1 = i+3 from rfl] at hh
    push_cast at hh
    linear_combination hh
  have h₃ := hg 0
  have h₅ := hg 2
  have h₇ := hg 4
  norm_num [coeff_eq_zero_of_natDegree_lt (show S.natDegree < 7 by omega)] at h₃ h₅ h₇
  have h₈ : (4:K) = 0 := by
    linear_combination 11*h₃-15*h₁-55/9*q*h₅-55/27*q^2*h₇
  norm_num at h₈

theorem shape (h : Clock 2 3 f S 1) (hm : f.Monic)
    (hd : f.natDegree = 9) (hr : f.rootMultiplicity 0 = 7) :
    ∃ p q : K, p ≠ 0 ∧ q ≠ 0 ∧ f = X^7*(X^2+C p*X+C q) := by
  obtain ⟨g,hg,hn⟩ := order_factor hm.ne_zero 0
  rw [hr,map_zero,sub_zero] at hg
  have gm := (monic_X.pow 7).of_mul_monic_left (show (_*g).Monic by rwa [← hg])
  have gd : g.natDegree = 2 := by
    have ht := hd
    rw [hg,(monic_X.pow 7).natDegree_mul gm,natDegree_X_pow] at ht
    omega
  have he : g = X^2+C (g.coeff 1)*X+C (g.coeff 0) := by
    ext j
    rw [coeff_add,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 2 < j by omega) with rfl|rfl|rfl|hl
    · simp
    · simp
    · simpa [gd] using gm.coeff_natDegree
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      split_ifs <;> first | omega | ring
  refine ⟨_,_,?_,by rw [coeff_zero_eq_eval_zero]; exact hn,hg.trans (congrArg _ he)⟩
  intro hz
  apply odd h hd hr (q := g.coeff 0)
  rw [hg]
  simpa [hz] using he

end J2.OneSixtyFive.Seven
