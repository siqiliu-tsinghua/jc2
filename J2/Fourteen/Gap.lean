module

public import J2.Fourteen.Digits
public import J2.Good.IntegralJet

/-! # The support of the fifth-power quotient through order forty-nine -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD Good

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

variable [CharP K 5]

def sparse (a b : K) := 1+C a*X^5+C b*X^10

theorem Visible.sparse (h : Visible f g l c) : g = Fourteen.sparse (g.coeff 5) (g.coeff 10) := by
  ext i
  rw [Fourteen.sparse,coeff_add,coeff_add,coeff_one,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hi : i = 0
  · simp [hi,h.g0]
  by_cases hj : i = 5
  · simp [hj]
  by_cases hk : i = 10
  · simp [hk]
  simp only [ite_eq_right hi,ite_eq_right hj,ite_eq_right hk,
    zero_add]
  by_cases hn : 14 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.gd.trans_lt hn)
  have hn' : (i:K) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff K 5]; omega
  have he := euler_coeff g i
  rw [h.silent,mul_zero,coeff_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn'

theorem sparse_pow (a b : K) : sparse a b^5 = 1+C (a^5)*X^25+C (b^5)*X^50 := by
  rw [sparse,add_pow_char _ _ 5,add_pow_char _ _ 5,one_pow,mul_pow,mul_pow,
    ← map_pow,← map_pow,← pow_mul,← pow_mul]

theorem Visible.far (h : Visible f g l c) : Agree 50 (g^25) 1 := by
  have hd : X^2 ∣ g-1 := X_pow_dvd_iff.mpr fun i hi => by
    rw [coeff_sub,h.sparse,Fourteen.sparse,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    simp [show i ≠ 5 by omega,show i ≠ 10 by omega]
  have hh := pow_dvd_pow_of_dvd hd 25
  rwa [show (25:ℕ) = 5*5 from rfl,pow_mul (g-1),sub_pow_char,sub_pow_char,
    one_pow,one_pow,← pow_mul,← pow_mul] at hh

def unit (b : K) := 1+C b*X^25

omit [CharP K 5] in
theorem Digits.near (h : Digits f g l c) :
    Agree 50 (l*g^21) (unit ((l*g^21).coeff 25)) := by
  apply Agree.of_coeff
  intro i hi
  rw [unit,coeff_add,coeff_one,coeff_C_mul_X_pow]
  by_cases h₀ : i = 0
  · simp [h₀,h.l0]
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,h.g0,one_pow]
  by_cases h₁ : i = 25
  · simp [h₁]
  rw [h.gap _ (by omega)]
  simp [h₀,h₁]

theorem Digits.low (h : Digits f g l c) :
    Agree 50 l (unit ((l*g^21).coeff 25)*g^4) := by
  have hv := h.near.mul (Agree.refl (g^4))
  rw [mul_assoc,← pow_add] at hv
  exact ((show Agree 50 (l*g^25) l by simpa using (Agree.refl l).mul h.far).symm).trans hv

theorem Digits.started (h : Digits f g l c) : f = 1 → g = 1 → False := by
  rintro rfl rfl
  have ht := h.next
  have h₂ : (2:K) ≠ 0 := by simpa using (natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide))
  simp [coeff_one,h₂] at ht
  have hu := h.low
  rw [one_pow,mul_one,ht,unit,map_zero,zero_mul,add_zero,one_pow,mul_one] at hu
  have hl : l = 1 := by
    ext i
    rcases lt_or_ge i 50 with hi|hi
    · exact hu.coeff hi
    rw [coeff_eq_zero_of_natDegree_lt (h.ld.trans_lt (by omega)),coeff_one]
    simp [show i ≠ 0 by omega]
  exact h.active.elim (· rfl) (fun hh => hh.elim (· rfl) (· hl))

end J2.Fourteen
