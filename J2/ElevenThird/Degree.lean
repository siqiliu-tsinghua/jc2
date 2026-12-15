module

public import Mathlib.Tactic.ComputeDegree
public import J2.ElevenThird.Source

/-! # Degree 53 suffices for the primitive of the third row -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}

theorem target_bound (ha : A.natDegree ≤ 12) (hp : p.natDegree ≤ 12)
    (hn : N.natDegree ≤ 28) (hh : H.natDegree ≤ 28) (c d : K) :
    (target A p N H c d).natDegree ≤ 92 := by
  have dp := (radial_le p).trans hp
  have dn := (radial_le N).trans hn
  have h₁ : (double p N).natDegree ≤ 40 := by
    unfold double
    compute_degree
    all_goals omega
  have dt := (theta_le 2 1 A H).trans (Nat.add_le_add ha hh)
  have h₂ : (correction A H).natDegree ≤ 40 := by
    unfold correction
    compute_degree
    all_goals omega
  have h₃ : (offset (double p N + 3*correction A H)).natDegree ≤ 40 := by
    have dh : (double p N+3*correction A H).natDegree ≤ 40 := by compute_degree; omega
    have db := (radial_le _).trans dh
    unfold offset
    compute_degree
    all_goals omega
  have h₄ : (offset (double p N + correction A H)).natDegree ≤ 40 := by
    have db := (radial_le _).trans (sum_le h₁ h₂)
    unfold offset
    compute_degree
    all_goals omega
  have da := natDegree_derivative_le A
  have da₂ := natDegree_derivative_le (derivative A)
  have da₃ := natDegree_derivative_le (derivative (derivative A))
  have dp' := natDegree_derivative_le p
  have dp₂ := natDegree_derivative_le (derivative p)
  have lo : (lower A p N H c d).natDegree ≤ 40 := by
    unfold lower
    compute_degree
    all_goals omega
  have up : (upper A p N H c d).natDegree ≤ 68 := by
    unfold upper lift
    compute_degree
    all_goals omega
  unfold target delta
  compute_degree
  all_goals omega

theorem Condition.bound [CharZero K] (h : Condition A p N H c d)
    (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12) (hn : N.natDegree ≤ 28)
    (hh : H.natDegree ≤ 28) :
    ∃ I, X^2 ∣ I ∧ I.natDegree ≤ 53 ∧
      (5*target A p N H c d + 441*column A I).natDegree ≤ 30 := by
  obtain ⟨I,hi,he⟩ := h
  refine ⟨I,hi,?_,he⟩
  have hd := target_bound ha.le hp hn hh c d
  have hc : (441*column A I).natDegree ≤ 92 := by
    have hz : (5*target A p N H c d).natDegree ≤ 92 := by compute_degree; omega
    have hx := diff_le (he.trans (by decide : 30 ≤ 92)) hz
    rwa [add_sub_cancel_left] at hx
  by_contra! ht
  have ha' := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  obtain ⟨hi',hd'⟩ := theta_degree (m := 5) (n := 3) ha'
    (ne_zero_of_natDegree_gt (by omega : 0 < I.natDegree)) (by omega)
  rw [← map_ofNat C (n := 441),natDegree_C_mul (by norm_num : (441:K) ≠ 0),
    column,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ha')) hi',
    natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ha'),natDegree_X_pow,
    natDegree_pow] at hc
  omega

end J2.ElevenThird
