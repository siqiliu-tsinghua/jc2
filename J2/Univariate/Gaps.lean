module

public import J2.Univariate.ClockRoots

/-! # Bounding root multiplicity by gaps in the support -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f : Polynomial K} {z : K} {u : ℕ}

/-- A lower bound on successive gaps, without a congruence assumption. -/
def Gaps (u : ℕ) (f : Polynomial K) : Prop :=
  ∀ ⦃i j : ℕ⦄, f.coeff i ≠ 0 → f.coeff j ≠ 0 → i < j → i+u ≤ j

/-- This operation kills the top term, and removes exactly one factor
at any nonzero root. -/
def trimTop (f : Polynomial K) : Polynomial K := X * derivative f - C (f.natDegree:K) * f

theorem coeff_trimTop (f : Polynomial K) (i : ℕ) :
    (trimTop f).coeff i = ((i:K)-f.natDegree)*f.coeff i := by
  rw [trimTop,coeff_sub,coeff_C_mul]
  cases i with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero,sub_mul,zero_mul]
  | succ i =>
    rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
    ring

theorem Gaps.trim (h : Gaps u f) : Gaps u (trimTop f) := by
  intro i j hi hj
  rw [coeff_trimTop] at hi hj
  exact h (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)

theorem Gaps.trim_degree (h : Gaps u f) (hn : trimTop f ≠ 0) :
    (trimTop f).natDegree + u ≤ f.natDegree := by
  have hh := leadingCoeff_ne_zero.mpr hn
  rw [← coeff_natDegree,coeff_trimTop] at hh
  have hi := right_ne_zero_of_mul hh
  have hf : f ≠ 0 := fun he => hi (by rw [he]; simp)
  apply h hi (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf)
  exact lt_of_le_of_ne (le_natDegree_of_ne_zero hi)
    fun he => left_ne_zero_of_mul hh (by rw [he,sub_self])

variable [CharZero K]

theorem trim_root_step (hz : z ≠ 0) {n : ℕ} (he : f.rootMultiplicity z = n+1) :
    trimTop f ≠ 0 ∧ n ≤ (trimTop f).rootMultiplicity z := by
  have hn : f ≠ 0 := fun hf => by simp [hf] at he
  obtain ⟨g,hg,hne⟩ := order_factor hn z
  rw [he] at hg
  let R := X * (C ((n:K)+1) * g + (X-C z) * derivative g) -
    C (f.natDegree:K) * (X-C z) * g
  have hR : trimTop f = (X-C z)^n * R := by
    dsimp only [R,trimTop]
    conv_lhs =>
      arg 1; arg 2; rw [hg,derivative_mul,derivative_pow,derivative_X_sub_C]
    conv_lhs => arg 2; arg 2; rw [hg]
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring
  have hval : R.eval z = z * (((n:K)+1)*g.eval z) := by simp [R]
  have hpos : (n:K)+1 ≠ 0 := by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (by omega)
  have hr : R ≠ 0 := fun h0 => mul_ne_zero hz (mul_ne_zero hpos hne)
    (by rw [← hval,h0,eval_zero])
  have ht : trimTop f ≠ 0 := by rw [hR]; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero z)) hr
  exact ⟨ht,(le_rootMultiplicity_iff ht).mpr ⟨R,hR⟩⟩

theorem Gaps.order_bound (h : Gaps u f) (hz : z ≠ 0) :
    u * f.rootMultiplicity z ≤ f.natDegree := by
  induction nd : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hu : u = 0
    · simp [hu]
    cases he : f.rootMultiplicity z with
    | zero => simp
    | succ k =>
      obtain ⟨hn,hord⟩ := trim_root_step hz he
      have hd := h.trim_degree hn
      have h₁ := ih _ (by omega : (trimTop f).natDegree < n) h.trim rfl
      have h₂ := Nat.mul_le_mul_left u hord
      rw [Nat.mul_succ]
      omega

theorem Gaps.mass {k : ℕ} (h : Gaps k f)
    (hf : f ≠ 0) (hz : z ≠ 0) :
    f.rootMultiplicity 0 + k*f.rootMultiplicity z ≤ f.natDegree := by
  obtain ⟨g,he,hg⟩ := order_factor hf 0
  have gn : g ≠ 0 := fun hh => hg (by rw [hh,eval_zero])
  rw [map_zero,sub_zero] at he
  have ht := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) gn,natDegree_X_pow] at ht
  have ho : f.rootMultiplicity z = g.rootMultiplicity z := by
    conv_lhs => rw [he]
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) gn),
      rootMultiplicity_eq_zero (by simp [hz]),zero_add]
  have hgap : Gaps k g := by
    intro i j hi hj hij
    have hh (l : ℕ) : f.coeff (l+f.rootMultiplicity 0) = g.coeff l := by
      conv_lhs => lhs; rw [he]
      rw [coeff_X_pow_mul]
    have := h (by rw [hh i]; exact hi) (by rw [hh j]; exact hj) (by omega)
    omega
  rw [ho,ht]
  exact Nat.add_le_add_left (hgap.order_bound hz) _

end J2
