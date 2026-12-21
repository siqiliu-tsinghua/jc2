module

public import J2.Pair400.Signal

/-! # 首修正的十项在剩余域上分离所有标记 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

variable [CharP K 31]

theorem small_ne (i : ℕ) (hi : 0 < i) (hj : i < 31) : (i:K) ≠ 0 :=
  Good.natCast_nonzero hi hj

theorem Mark.coeffs (h : Mark K m 1 a b) : (m:K) ≠ 0 ∧ (19-(m:K)) ≠ 0 := by
  have hp : (31:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 31
  cases h with
  | ten =>
    refine ⟨small_ne _ (by decide) (by decide),?_⟩
    intro he
    apply small_ne (K := K) 26 (by decide) (by decide)
    push_cast at he ⊢
    linear_combination he+hp
  | two =>
    refine ⟨small_ne _ (by decide) (by decide),?_⟩
    intro he
    apply small_ne (K := K) 8 (by decide) (by decide)
    push_cast at he ⊢
    linear_combination he

theorem Mark.last (h : Mark K m 1 a b) (hw : w ≠ 0 ∨ u ≠ 0)
    (he : cube w u a b m 1 = cube w v a d m 1) : b = d := by
  have h₁ := congrArg (fun p => coeff p 1) he
  have h₂ := congrArg (fun p => coeff p 2) he
  have h₃ := congrArg (fun p => coeff p 3) he
  simp only [cube,coeff_add,coeff_C,coeff_C_mul_X_pow,Nat.cast_one] at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  have hd : b*u = d*v := by
    apply mul_left_cancel₀ (mul_ne_zero h.coeffs.2 h.ne)
    linear_combination h₃
  have hu : u = v := by
    have hn : (26:K) ≠ 0 := by exact_mod_cast small_ne (K := K) 26 (by decide) (by decide)
    have h4 : (4:K) ≠ 0 := by exact_mod_cast small_ne (K := K) 4 (by decide) (by decide)
    apply mul_left_cancel₀ (mul_ne_zero h4 (mul_ne_zero (mul_ne_zero hn h.coeffs.1) h.ne))
    linear_combination ((1-5*((m:K)+1))*a)*(-h₁) - 4*h₂ + 76*hd
  subst v
  rcases hw with hw|hw
  · have hn : (4:K) ≠ 0 := by exact_mod_cast small_ne (K := K) 4 (by decide) (by decide)
    apply mul_left_cancel₀ (mul_ne_zero hn hw)
    linear_combination -h₁
  exact mul_right_cancel₀ hw hd

theorem Mark.separate (h : Mark K m n a b) (h' : Mark K r s c d)
    (hw : w ≠ 0 ∨ u ≠ 0) (hw' : w ≠ 0 ∨ v ≠ 0)
    (he : GD.Agree 10 (signal w u (bin m n a b)) (signal w v (bin r s c d))) :
    bin m n a b = bin r s c d := by
  rw [h.factor,h'.factor] at he
  have hm (t : K) := h.mass_eq (t := t) h' (cube_ne hw _ _ _ _) (cube_bound ..) (cube_ne hw' _ _ _ _)
    (cube_bound ..) he
  obtain ⟨rfl,rfl,rfl,hn⟩ := h.common h' (fun t ht => hm t ht)
  rcases hn with rfl|rfl
  · have hh : GD.Agree 10 (cube w u a b m 1) (cube w v a d m 1) := by
      apply (GD.xpow_cancel (f := bin (m-1) (1-1) a b)
        (by rw [← coeff_zero_eq_eval_zero,bin_unit]; exact one_ne_zero)).mp
      rw [mul_sub]
      simpa only [GD.Agree,bin,Nat.sub_self,pow_zero] using he
    have hx := short_equal hh ((cube_bound ..).trans_lt (by decide))
      ((cube_bound ..).trans_lt (by decide))
    rw [h.last hw hx]
  rfl

theorem Mark.nonconstant (h : Mark K m n a b) (hw : w ≠ 0 ∨ u ≠ 0) (hw' : w ≠ 0 ∨ v ≠ 0) :
    ¬ GD.Agree 10 (signal w u (bin m n a b)) (signal w v 1) := by
  rw [h.factor]
  exact h.different (cube_ne hw _ _ _ _) (cube_bound ..) (signal_small hw').1 (signal_small hw').2

end J2.Pair400
