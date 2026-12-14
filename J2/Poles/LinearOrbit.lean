module

public import J2.Univariate.Orbits
public import J2.Univariate.Change

/-! # Noncancellation for a linear orbit and the origin -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {f L : Polynomial K} {b : ℕ} {z A B : K}

/-- A simple zero and one orbit. Its derivative on the nonzero orbit
is minus the orbit size times its derivative at zero. -/
theorem Orbits.derivative_value (h : Orbits f L b 1) (hl : L.natDegree ≤ 1) :
    eval 0 (derivative f) = L.eval 0 ∧ ∀ z, f.IsRoot z → z ≠ 0 →
      eval z (derivative f) = -(b:K)*L.eval 0 := by
  have hf : f = C (L.coeff 1)*X^(b+1)+C (L.eval 0)*X := by
    conv_lhs => rw [h.split,pow_one,eq_X_add_C_of_natDegree_le_one hl,map_add,map_mul,
      expand_C,expand_X,expand_C]
    rw [pow_succ,coeff_zero_eq_eval_zero]
    ring
  simp only [hf,IsRoot,map_add,derivative_C_mul,derivative_pow_succ,derivative_X,
    eval_add,eval_mul,eval_C,eval_pow,eval_X,mul_one,zero_pow h.pp.ne',mul_zero,zero_add,true_and]
  intro z hz hn
  rw [pow_succ] at hz
  have h₀ : L.coeff 1*z^b + L.eval 0 = 0 := mul_right_cancel₀ hn (by linear_combination hz)
  linear_combination ((b:K)+1)*h₀

theorem Orbits.linear_derivative (h : Orbits f L b 1) (hl : L.natDegree ≤ 1)
    (hz : f.IsRoot z) :
    eval z (derivative f) = L.eval 0 ∨ eval z (derivative f) = -(b:K)*L.eval 0 := by
  obtain ⟨h₀,h₁⟩ := h.derivative_value hl
  by_cases hn : z = 0
  · exact .inl (hn ▸ h₀)
  exact .inr (h₁ z hz hn)

variable [CharZero K]

theorem Orbits.linear_order (h : Orbits f L b 1) (hl : L.natDegree ≤ 1)
    (hz : f.IsRoot z) : f.rootMultiplicity z = 1 := by
  apply simple_order hz
  rcases h.linear_derivative hl hz with he|he <;> rw [he]
  · exact h.nz
  · exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr h.pp.ne')) h.nz

theorem Orbits.linear_separable [IsAlgClosed K] (h : Orbits f L b 1)
    (hl : L.natDegree ≤ 1) : f.Separable := by
  classical
  apply (nodup_roots_iff_of_splits h.full_ne (IsAlgClosed.splits _)).mp
  apply Multiset.nodup_iff_count_le_one.mpr
  intro t
  rw [count_roots]
  by_cases he : f.IsRoot t
  · exact (h.linear_order hl he).le
  rw [rootMultiplicity_eq_zero he]
  decide

/-- Positive integer multiples of a common nonzero scalar cannot cancel,
even when the base field carries no chosen order. -/
theorem scaled_sum_ne {l : List K} (hl : l ≠ []) (hn : B ≠ 0)
    (h : ∀ v ∈ l, ∃ n : ℕ, 0 < n ∧ A*v = n*B) : l.sum ≠ 0 := by
  suffices ∃ n : ℕ, 0 < n ∧ A*l.sum = n*B by
    obtain ⟨n,hp,he⟩ := this
    exact fun hy => mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hn (he.symm.trans (by rw [hy,mul_zero]))
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨n,hp,he⟩ := h a (by simp)
    by_cases hh : l = []
    · exact ⟨n,hp,by simpa [hh] using he⟩
    obtain ⟨m,hq,hf⟩ := ih hh (fun v hv => h v (List.mem_cons_of_mem _ hv))
    exact ⟨n+m,Nat.add_pos_left hp _,by rw [List.sum_cons,mul_add,he,hf,Nat.cast_add,add_mul]⟩

end J2
