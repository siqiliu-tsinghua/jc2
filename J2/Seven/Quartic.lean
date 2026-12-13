module

public import J2.Seven.Ode

/-! # The forced quartic and its simple zeros -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Seven

variable {K : Type*} [Field K] {α J γ : K} {q : Polynomial K}

theorem clock_simple (hj : J ≠ 0) (he : clock α q = C J) (hr : q.eval γ = 0) :
    γ ≠ α ∧ (derivative q).eval γ ≠ 0 := by
  have ht := congrArg (eval γ) he
  simp only [clock,lin,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_ofNat,hr,mul_zero,add_zero] at ht
  have hn := ht.trans_ne hj
  exact ⟨sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hn)),right_ne_zero_of_mul hn⟩

variable [CharZero K]

theorem explicit (ha : α ≠ 0) (he : clock α q = C J) :
    C (3315*α^5)*q = C J*quartic α := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (ode_vanish ha (by decide : ¬4 ∣ 17)
    (f := lin α^2*(C (3315*α^5)*q-C J*quartic α)) ?_)).resolve_left
    (pow_ne_zero _ (X_sub_C_ne_zero _))
  have hc := clock_quartic α
  unfold clock at he hc
  unfold ode
  rw [derivative_mul,derivative_pow,derivative_X_sub_C,map_sub,derivative_mul,derivative_mul,derivative_C,derivative_C]
  norm_num [map_ofNat] at he hc ⊢
  linear_combination lin α^2*(3315*C α^5)*he - lin α^2*C J*hc

theorem degree_quartic (α : K) : (quartic α).natDegree = 4 := by
  have hd : (2048*lin α^4).natDegree = 4 := by
    rw [← map_ofNat (C : K →+* Polynomial K) 2048,natDegree_C_mul (by norm_num),natDegree_pow,
      natDegree_X_sub_C]
  have hb : NinetyNine.Eight.Cap (C α) 0 := (natDegree_C _).le
  have hh : NinetyNine.Eight.Cap (lin α) 1 := (natDegree_X_sub_C _).le
  unfold quartic
  rw [natDegree_add_eq_right_of_natDegree_lt _,hd]
  rw [hd]
  have hc := ((((hb.pow 4).scale 3315).add (((hb.pow 3).scale 10608).mul hh)).add
    (((hb.pow 2).scale 14144).mul (hh.pow 2))).add ((hb.scale 8704).mul (hh.pow 3))
  exact lt_of_le_of_lt hc (by decide)

theorem clock_degree (ha : α ≠ 0) (hj : J ≠ 0) (he : clock α q = C J) : q.natDegree = 4 := by
  have hh := congrArg natDegree (explicit ha he)
  rwa [natDegree_C_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)),natDegree_C_mul hj,
    degree_quartic] at hh

theorem special (ha : α ≠ 0) (hj : J ≠ 0) (he : clock α q = C J)
    (hr : q.eval γ = 0) : 64*γ ≠ 39*α := by
  intro hh
  have h₀ : (quartic α).eval γ = 0 := by
    have ht := congrArg (eval γ) (explicit ha he)
    rw [eval_mul,hr,mul_zero,eval_mul,eval_C] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left hj
  have hγ : γ = 39*α/64 := (eq_div_iff (by norm_num : (64:K) ≠ 0)).mpr (by rw [mul_comm,hh])
  have h₁ : 8192*(quartic α).eval γ = 7031505*α^4 := by
    simp only [quartic,lin,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_ofNat,eval_X,hγ]
    field_simp
    ring
  rw [h₀,mul_zero] at h₁
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha) h₁.symm

theorem clock_obstruction (ha : α ≠ 0) (hj : J ≠ 0) (he : clock α q = C J)
    (hr : q.eval γ = 0) :
    3*(γ-α)*(derivative (derivative q)).eval γ + 10*(derivative q).eval γ ≠ 0 := by
  intro hh
  have ht := congrArg (eval γ) (congrArg derivative he)
  simp only [clock,derivative_add,derivative_mul,derivative_sub,derivative_X,
    derivative_ofNat,derivative_C,eval_mul,eval_sub,eval_X,eval_C,eval_add,eval_zero,eval_one,
    eval_ofNat,lin,hr] at ht
  apply special ha hj he hr
  apply mul_right_cancel₀ (clock_simple hj he hr).2
  linear_combination 4*γ*hh - 3*ht

end J2.Seven
