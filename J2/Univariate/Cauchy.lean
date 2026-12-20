module

public import J2.Univariate.Clock

/-! # The numerator of the Cauchy transform of a polynomial functional -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial

variable {K : Type*} [Field K] {M : Type*} [AddCommMonoid M] [Module K M]

/-- Extend prescribed values on the powers of X by linearity. -/
def functional (v : ℕ → M) : K[X] →ₗ[K] M :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton K M (v j)

theorem functional_monomial (v : ℕ → M) (j : ℕ) (c : K) :
    functional v (monomial j c) = c • v j := by
  rw [functional,lsum_apply,sum_monomial_index _ _ (by simp)]
  rfl

theorem functional_pow (v : ℕ → M) (j : ℕ) :
    functional (K:=K) v (X^j) = v j := by
  rw [← one_mul (X^j : K[X]),← map_one C,C_mul_X_pow_eq_monomial,functional_monomial,one_smul]

variable (μ : K[X] →ₗ[K] K)

def partialNumerator : ℕ → K[X]
  | 0 => 0
  | j+1 => X * partialNumerator j + C (μ (X^j))

/-- Multiply the series ∑ μ(X^j) X^(-1-j) by F and retain the polynomial part. -/
def numerator : K[X] →ₗ[K] K[X] := functional (partialNumerator μ)

theorem numerator_X_mul (F : K[X]) :
    numerator μ (X*F) = X*numerator μ F + C (μ F) := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [mul_add,map_add,hP,hQ,map_add,map_add,map_add,mul_add]
    ring
  | monomial j c =>
    rw [X_mul_monomial,numerator,functional_monomial,functional_monomial,
      ← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,map_smul,partialNumerator,
      smul_eq_C_mul,smul_eq_C_mul,smul_eq_mul,map_mul]
    ring

theorem numerator_linear (u : K) (F : K[X]) :
    numerator μ ((X-C u)*F) = (X-C u)*numerator μ F + C (μ F) := by
  rw [sub_mul,map_sub,numerator_X_mul,← smul_eq_C_mul,map_smul,smul_eq_C_mul]
  ring

theorem numerator_eval (u : K) (F : K[X]) :
    (numerator μ ((X-C u)*F)).eval u = μ F := by simp [numerator_linear]

theorem numerator_derivative (u : K) (F : K[X]) :
    (derivative (numerator μ ((X-C u)^2*F))).eval u = μ F := by
  rw [sq,mul_assoc,numerator_linear,derivative_add,derivative_mul]
  simp [numerator_eval]

theorem partial_coeff (j d : ℕ) :
    (partialNumerator μ j).coeff d = if d < j then μ (X^(j-1-d)) else 0 := by
  induction j generalizing d with
  | zero => simp [partialNumerator]
  | succ j ih =>
    cases d with
    | zero => simp [partialNumerator]
    | succ d =>
      rw [partialNumerator,coeff_add,coeff_X_mul,coeff_C_succ,add_zero,ih]
      simp [Nat.sub_sub,add_comm]

theorem numerator_coeff (F : K[X]) {d s : ℕ} (hf : F.natDegree ≤ d+s+1)
    (he : ∀ i < s, μ (X^i) = 0) :
    (numerator μ F).coeff d = F.coeff (d+s+1) * μ (X^s) := by
  rw [numerator,functional,lsum_apply,coeff_sum,Polynomial.sum]
  simp only [LinearMap.toSpanSingleton_apply,smul_eq_C_mul,coeff_C_mul,partial_coeff]
  rw [Finset.sum_eq_single (d+s+1)]
  · rw [ite_eq_left (by omega),show d+s+1-1-d = s by omega]
  · intro j hj hne
    have hh := le_natDegree_of_mem_supp j hj
    split
    · rw [he _ (by omega),mul_zero]
    exact mul_zero _
  · intro hn
    rw [notMem_support_iff.mp hn,zero_mul]

theorem numerator_degree (F : K[X]) {d s : ℕ} (hf : F.natDegree ≤ d+s+1)
    (he : ∀ i < s, μ (X^i) = 0) : (numerator μ F).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [numerator_coeff μ F (by omega) he,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]

theorem numerator_top {F : K[X]} {d s : ℕ} (hm : F.Monic) (hf : F.natDegree = d+s+1)
    (he : ∀ i < s, μ (X^i) = 0) (hn : μ (X^s) ≠ 0) :
    (numerator μ F).natDegree = d ∧ (numerator μ F).leadingCoeff = μ (X^s) := by
  have hc := numerator_coeff μ F hf.le he
  rw [← hf,hm.coeff_natDegree,one_mul] at hc
  have hd := le_antisymm (numerator_degree μ F hf.le he) (le_natDegree_of_ne_zero (hc.trans_ne hn))
  exact ⟨hd,by rwa [leadingCoeff,hd]⟩

theorem numerator_second (u : K) (F : K[X]) :
    (derivative (derivative (numerator μ ((X-C u)^3*F)))).eval u = 2*μ F := by
  rw [pow_succ',mul_assoc,numerator_linear,derivative_add,derivative_mul]
  simp [derivative_mul,numerator_derivative,two_mul]

theorem numerator_mul (F G : K[X]) :
    numerator μ (F*G) = F*numerator μ G +
      numerator (μ.comp (LinearMap.mul K K[X] G)) F := by
  let ν := μ.comp (LinearMap.mul K K[X] G)
  have hp (j : ℕ) : numerator μ (X^j*G) = X^j*numerator μ G + numerator ν (X^j) := by
    induction j with
    | zero =>
      have hz : numerator ν (X^0) = 0 := (functional_pow _ _).trans rfl
      rw [hz,pow_zero,one_mul,one_mul,add_zero]
    | succ j hj =>
      rw [pow_succ',mul_assoc,numerator_X_mul,hj,numerator_X_mul]
      change _ = _ + (X * numerator ν (X^j) + C (μ (G*X^j)))
      rw [mul_comm G]
      ring
  induction F using Polynomial.induction_on' with
  | add U V hu hv =>
    rw [add_mul,map_add,hu,hv,add_mul,map_add]
    ring
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,mul_assoc,← smul_eq_C_mul,map_smul,hp,
      smul_eq_C_mul,← smul_eq_C_mul (p := X^j),map_smul,smul_eq_C_mul,smul_eq_C_mul]
    ring

end J2.Moment
