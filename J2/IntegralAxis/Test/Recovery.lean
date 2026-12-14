module

public import J2.IntegralAxis.Test.Rule

/-! # Recovery of all prescribed root coefficients, including resonant slots -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis.Test
open Polynomial Check.Lanes

variable {K : Type*} [Field K] {p k i n j : ℕ} {s u a b c : K}
    {f g φ ψ : Polynomial K} {e : Form.Env K} {Q : ℕ → Form}
variable {R : Rule} {D : Table}
variable [CharP K p]

theorem Instance.root (h : Instance R e c f g φ) (v : Valid R p)
    (hd : checkRoot p R D = true) : Known e (R.depth+1) D.coef φ := by
  have hk := v.big
  have hx := v.char
  have hy := R.bounds
  have hc := h.coefficient v hd
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hl : i < 2
    · exact h.start D i hl
    have he := h.solved v hd (le_of_not_gt hl) (by omega : i ≤ R.depth)
    have hh : Known e i D.coef φ := fun j hj => ih j hj (by omega)
    by_cases ha : R.a = 0
    · have hd' : R.depth = 2*R.k := by simp [Rule.depth,ha]
      by_cases hz : R.diagonal i % (p:ℤ) = 0
      · simp only [solve,ha,hz,↓reduceIte] at he
        exact h.free v (by omega) he
      have h₁ := v.diagonal e ha hz
      simp only [solve,ha,hz,↓reduceIte] at he
      unfold row at he
      have ht := difference (C := .code D.constant) h.model
        (hh.less (by omega : i-1+1 ≤ i)) (by omega)
      rw [he,hc,sub_self,mul_zero,zero_mul,sub_zero,eval_num e R.a,ha,Nat.cast_zero,
        mul_zero,zero_mul,add_zero,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)] at ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left h₁)
    by_cases hz : i = 2
    · simp only [solve,ha,hz,↓reduceIte] at he
      subst i
      exact h.free v (by omega) he
    simp only [solve,ha,hz,↓reduceIte,row] at he
    have ht := difference (C := .code D.constant) h.model
      (hh.less (by omega : i-2+1 ≤ i)) (by omega)
    have hn : (i:K)*(R.a:K) ≠ 0 := mul_ne_zero
      (Good.natCast_nonzero (p := p) (by omega) (by omega))
      (Good.natCast_nonzero (p := p) (by omega) v.small)
    rw [he,hc,sub_self,mul_zero,zero_mul,sub_zero,hh (i-2+1) (by omega),
      sub_self,mul_zero,zero_add,eval_num,← Nat.cast_ofNat (R := K) (n := 2),
      ← Nat.cast_add,Nat.sub_add_cancel (by omega)] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hn)

theorem Instance.extra (h : Instance R e c f g φ) (v : Valid R p)
    (hd : checkRoot p R D = true) (hn : n < 2*R.k) : (row R D n).eval e = 0 := by
  have hb := R.bounds
  have hh := h.root v hd
  have ht := difference (C := .code D.constant) h.model (hh.less (by omega : n+1 ≤ R.depth+1)) hn
  rw [h.coefficient v hd,sub_self,mul_zero,zero_mul,sub_zero,
    hh (n+1) (by omega),sub_self,mul_zero,zero_add] at ht
  by_cases ha : R.a = 0
  · rw [show (num R.a).eval e = 0 by simp [ha],mul_zero,zero_mul] at ht
    exact ht
  have hi : R.depth = 2*R.k+1 := by simp [Rule.depth,ha]
  rw [hh (n+2) (by omega),sub_self,mul_zero] at ht
  exact ht

end J2.IntegralAxis.Test
