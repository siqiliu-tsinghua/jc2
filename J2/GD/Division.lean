module

public import J2.GD.Radical

/-! # Finite descending division for (245) -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {B L Q T U V W J R : Polynomial K} {n : ℕ} {a : K}

theorem operator_add (n : ℕ) (Q T U V : Polynomial K) :
    operator n Q T (U+V) = operator n Q T U + operator n Q T V := by
  simp only [operator,map_add]; ring

theorem operator_sub (n : ℕ) (Q T U V : Polynomial K) :
    operator n Q T (U-V) = operator n Q T U - operator n Q T V := by
  simp only [operator,map_sub]; ring

theorem operator_C_mul (n : ℕ) (Q T : Polynomial K) (a : K) (U : Polynomial K) :
    operator n Q T (C a*U) = C a*operator n Q T U := by
  simp only [operator,derivative_mul,derivative_C]; ring

theorem operator_zero (n : ℕ) (Q T : Polynomial K) : operator n Q T 0 = 0 := by
  simp [operator]

variable [CharZero K]

theorem degree_shift (n : ℕ) (hb : 0 < B.natDegree) (hl : L ≠ 0) :
    op n B L ≠ 0 ∧ (op n B L).natDegree+1 = B.natDegree+L.natDegree := by
  have hB : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; omega
  have h₀ : op n B L ≠ 0 := fun e =>
    hl (op_injective hb (e.trans (by simp [op] : (0:Polynomial K) = op n B 0)))
  have hp := pow_ne_zero n hl
  have hd := op_identity n B L
  have ht := right_ne_zero_of_mul (ne_of_eq_of_ne hd (mul_ne_zero hp h₀))
  have hg := congrArg natDegree hd
  rw [natDegree_mul hl ht,natDegree_mul hp h₀,natDegree_derivative,natDegree_mul hB hp] at hg
  exact ⟨h₀,by omega⟩

theorem operator_degree (n : ℕ) (hb : 0 < B.natDegree) (hq : Q ≠ 0)
    (ht : derivative B*Q = B*T) (hw : W ≠ 0) :
    operator n Q T W ≠ 0 ∧
    (operator n Q T W).natDegree+1 = Q.natDegree + W.natDegree := by
  obtain ⟨hn,hd⟩ := degree_shift n hb (mul_ne_zero hq hw)
  rw [operator_eq n W ht] at hn hd
  have ho := right_ne_zero_of_mul hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) ho,natDegree_mul hq hw] at hd
  exact ⟨ho,by omega⟩

/-- One ordinary cancellation of leading terms. -/
theorem drop (n : ℕ) (hb : 0 < B.natDegree) (hq : Q ≠ 0)
    (ht : derivative B*Q = B*T) (hj : J ≠ 0) (hle : Q.natDegree ≤ J.natDegree+1) :
    ∃ W, J - operator n Q T W = 0 ∨ (J - operator n Q T W).natDegree < J.natDegree := by
  let d := J.natDegree+1-Q.natDegree
  let G := operator n Q T (X^d)
  obtain ⟨hg,hd⟩ := operator_degree n hb hq ht (pow_ne_zero d X_ne_zero)
  change G ≠ 0 at hg
  change G.natDegree+1 = _ at hd
  rw [natDegree_X_pow] at hd
  have he : J.natDegree = G.natDegree := by unfold d at *; omega
  let b := J.leadingCoeff/G.leadingCoeff
  have hl := leadingCoeff_ne_zero.mpr hg
  have hn : b ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hj) hl
  refine ⟨C b*X^d,?_⟩
  rw [operator_C_mul]
  change J - C b*G = 0 ∨ _
  by_cases hz : J - C b*G = 0
  · exact .inl hz
  right
  apply natDegree_lt_natDegree hz
  apply degree_sub_lt_left _ hj
  · rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ hl]
  · rw [degree_eq_natDegree hj,degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hn) hg),
      natDegree_C_mul hn,he]

/-- Existence is independent of any bound on the degree of the rectangle. -/
theorem divide (n : ℕ) (hb : 0 < B.natDegree) (hq : Q ≠ 0)
    (ht : derivative B*Q = B*T) (J : Polynomial K) :
    ∃ W R, J = operator n Q T W+R ∧ (R = 0 ∨ R.natDegree+1 < Q.natDegree) := by
  induction he : J.natDegree using Nat.strong_induction_on generalizing J with
  | h d ih =>
    by_cases h : J = 0 ∨ J.natDegree+1 < Q.natDegree
    · exact ⟨0,J,by rw [operator_zero,zero_add],h⟩
    push Not at h
    obtain ⟨W,hw⟩ := drop n hb hq ht h.1 h.2
    rcases hw with hz|hl
    · exact ⟨W,0,by rw [add_zero,sub_eq_zero.mp hz],.inl rfl⟩
    obtain ⟨U,R,hu,hr⟩ := ih _ (hl.trans_eq he) (J-operator n Q T W) rfl
    exact ⟨W+U,R,by rw [operator_add]; linear_combination hu,hr⟩

theorem exact_iff (hb : 0 < B.natDegree) (hq : Q ≠ 0) (ht : derivative B*Q = B*T)
    (he : J = operator n Q T W + R) (hr : R = 0 ∨ R.natDegree+1 < Q.natDegree) :
    (∃ U, operator n Q T U = J) ↔ R = 0 := by
  constructor
  · rintro ⟨U,hu⟩
    by_contra h
    have e : operator n Q T (U-W) = R := by rw [operator_sub,hu,he,add_sub_cancel_left]
    have hn : U-W ≠ 0 := by intro hz; rw [hz,operator_zero] at e; exact h e.symm
    have hd := (operator_degree n hb hq ht hn).2
    rw [e] at hd
    have := hr.resolve_left h
    omega
  · intro hz
    exact ⟨W,by rw [he,hz,add_zero]⟩

end J2.GD
