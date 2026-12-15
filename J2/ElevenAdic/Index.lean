module

public import J2.ElevenFive.Survivors
public import J2.Good.IntegralJet

/-! # The three pure angular multiplicities and the exact source factor at 29 -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}

inductive Index : ℕ → ℕ → Prop
  | two : Index 2 13
  | five : Index 5 18
  | ten : Index 10 7

theorem Index.left (h : Index j k) : 0 < j ∧ j ≤ 11 := by cases h <;> decide
theorem Index.right (h : Index j k) : 0 < k ∧ k ≤ 18 := by cases h <;> decide
theorem Index.exists (h : j = 2 ∨ j = 5 ∨ j = 10) : ∃ k, Index j k := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,.two⟩
  · exact ⟨_,.five⟩
  · exact ⟨_,.ten⟩

theorem source [CharZero K] (h : Pure f g J) :
    J = 29*(f^5-g^3).coeff 29 := by
  obtain ⟨l,hl,_⟩ := Good.balance (by decide : 0 < 5) (by decide : 0 < 3)
    (by decide : 0 < 29) h.f0 h.g0 h.jn h.eqn
  have he := hl.first
  rw [bracket_eq,h.eqn,mul_assoc] at he
  have ht := congrArg (fun p => coeff p 29) he
  rw [coeff_natCast_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    hl.l0,mul_one] at ht
  exact ht.symm

variable [CharP K 29]

theorem Index.balance (h : Index j k) (R : Type*) [CommRing R] [CharP R 29] :
    (5:R)*j = 3*k := by
  have hz : (29:R) = 0 := CharP.cast_eq_zero R 29
  cases h <;> push_cast
  · linear_combination -hz
  · linear_combination -hz
  · linear_combination hz

theorem Index.power (h : Index j k) (u : K[X]) (hu : u ≠ 0) :
    bracket 5 3 (u^j) (u^k) = 0 := by
  apply mul_left_cancel₀ hu
  rw [bracket,mul_zero]
  push_cast
  linear_combination
    5*X*u^k*scaled_derivative_pow u j - 3*X*u^j*scaled_derivative_pow u k +
      X*u^k*u^j*derivative u*h.balance (K[X])

theorem Index.companion (h : Index j k) (hg : g.coeff 0 = 1) (hd : g.natDegree ≤ 18)
    (he : bracket 5 3 (Good.linear 1^j) g = 0) : g = Good.linear 1^k := by
  have hf : (Good.linear (1:K)^j).coeff 0 = 1 := by simp [coeff_linear]
  have hv : (Good.linear (1:K)^k).natDegree ≤ 18 := by
    simp [Good.linear,natDegree_pow,h.right.2]
  apply eq_of_precision (k := 19) (Nat.lt_succ_of_le hd) (Nat.lt_succ_of_le hv)
  apply determine (a := 0) (b := 1) (m := 5) (n := 3) hf (j := 1)
  · simp [X_dvd_iff,hg,coeff_linear]
  · intro i hi hl
    rw [zero_add,one_mul]
    exact (unit29 (by decide : 0 < 3) (by decide)).mul (unit29 hi (by omega))
  have ht : bracket 5 3 (Good.linear (1:K)^j) (g-Good.linear 1^k) = 0 := by
    have hb := h.power (Good.linear (1:K)) (Good.linear_ne _)
    simp only [bracket,map_sub] at he hb ⊢
    linear_combination he-hb
  simp [ht]

theorem row29 (i : ℕ) (hi : i < 29) :
    (Good.linear (1:K)^(i+29)).coeff 29 = 1 := by
  have h : (Good.linear (1:K)^i).natDegree ≤ i := by simp [Good.linear,natDegree_pow]
  have hz : Good.linear (1:K)^29 = 1+X^29 := by
    simp only [Good.linear,map_one,one_mul,add_pow_char,one_pow]
  rw [pow_add,hz,mul_add,mul_one,coeff_add,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi),
    coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_linear]
  simp

theorem Index.nonzero (h : Index j k) :
    ((Good.linear (1:K)^j)^5-(Good.linear 1^k)^3).coeff 29 ≠ 0 := by
  rw [coeff_sub,← pow_mul,← pow_mul]
  have h₀ (i : ℕ) (hi : i < 29) : (Good.linear (1:K)^i).coeff 29 = 0 := by
    simp [coeff_linear,Nat.choose_eq_zero_of_lt hi]
  cases h with
  | two => rw [h₀ _ (by decide),row29 10 (by decide)]; simp
  | five => rw [h₀ _ (by decide),row29 25 (by decide)]; simp
  | ten => rw [row29 21 (by decide),h₀ _ (by decide)]; simp

end J2.ElevenAdic
