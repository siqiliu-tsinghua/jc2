module

public import J2.Section.Chart
public import J2.Poles.EndForm

/-! # Unit total weight at a narrow terminal angle -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K}
    {a b d e k m n r s D c : ℕ}

theorem total (h : Bound (inward a b) P (-((a:ℤ)*m))) (ha : a ≤ b)
    (hd : b*(d-1) < a*m) : Bound (inward 1 1) P (-(d:ℤ)) := by
  intro i hi
  have hh := h i hi
  rw [wt_inward] at hh ⊢
  norm_num at hh ⊢
  have hl : a*m ≤ b*i 0 + a*i 1 := by exact_mod_cast hh
  by_contra! hu
  have h₁ : i 0 + i 1 ≤ d-1 := by omega
  have h₂ := Nat.mul_le_mul_left b h₁
  rw [mul_add] at h₂
  have h₃ := Nat.mul_le_mul_right (i 1) ha
  omega

private theorem on_axis (h : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b)
    (he : b*n = a*m) : (initialCol P a b m).eval 0 = entry P n 0 := by
  have hw : wt (inward a b) (idx n 0) = -((a:ℤ)*m) := by
    rw [wt_inward,idx_left,idx_right,← Nat.cast_mul,he]
    simp
  have hv := profile_coeff (homogeneous_face (inward a b) (-((a:ℤ)*m)) P)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) hw
  rw [idx_right,coeff_face,ite_eq_left hw] at hv
  rw [← coeff_zero_eq_eval_zero,initialCol,h.border_reindex,hv]
  rfl

theorem pole_lead (h : Bound (inward a b) P (-((a:ℤ)*m))) (ha : a < b)
    (he : b*n = a*m) (hn : 0 < n) (hnz : (initialCol P a b m).eval 0 ≠ 0) :
    Bound (inward 1 1) P (-(n:ℤ)) ∧
    ∀ t : K, (border (reindex (inward 1 1) (-(n:ℤ)) 1 P)).eval t ≠ 0 := by
  have hh := total h ha.le (d := n) (he ▸ Nat.mul_lt_mul_of_pos_left
    (show n-1 < n by omega) (show 0 < b by omega))
  have hh' : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-((↑(1:ℕ):ℤ)*↑n)) := by simpa
  have hd : (initialCol P 1 1 n).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra hv
    change (initialCol P 1 1 n).coeff j ≠ 0 at hv
    rw [initialCol,hh'.border_reindex] at hv
    obtain ⟨i,hi,hj'⟩ := profile_hit hv
    obtain ⟨hu,hw⟩ := mem_face_iff.mp hi
    have hl := h i hu
    rw [wt_inward] at hw hl
    norm_num at hw hl
    have hs : i 0+i 1 = n := by omega
    have h₁ : a*m ≤ b*i 0 + a*i 1 := by exact_mod_cast hl
    have h₂ := Nat.mul_lt_mul_of_pos_right ha (show 0 < i 1 by omega)
    rw [← he,← hs,mul_add] at h₁
    omega
  refine ⟨hh,fun t => ?_⟩
  rw [← show initialCol P 1 1 n = border (reindex (inward 1 1) (-(n:ℤ)) 1 P) by
    simp [initialCol]]
  rw [on_axis h (by omega) he] at hnz
  have hi := on_axis (m := n) (a := 1) (b := 1) hh' (by decide) (n := n) rfl
  rw [eq_C_of_natDegree_eq_zero hd,eval_C] at hi ⊢
  exact hi.trans_ne hnz

theorem terminal [CharZero K] (h : Chart P Q r s D c k) (u : Tie P Q r s k a b)
    (hw : a < b) (hg : ¬ b ∣ r*k) (hd : b*D = a*k+1)
    (he : b*((r+s)*D-c)+a = a*(r*k+s*k))
    (hp : b*(e-1) < a*(r*k)) (hq : b*n = a*(s*k)) (hn : 0 < n) :
    Bound (inward 1 1) P (-(e:ℤ)) ∧ Bound (inward 1 1) Q (-(n:ℤ)) ∧
    ∀ t : K, (border (reindex (inward 1 1) (-(n:ℤ)) 1 Q)).eval t ≠ 0 := by
  refine ⟨total u.first hw.le hp,pole_lead u.second hw hq hn ?_⟩
  obtain ⟨J,hj,he'⟩ := h.equation
  have hl := u.first.initial_gap u.coprime (Nat.zero_le _) (by simpa)
  rw [coeff_zero_eq_eval_zero] at hl
  intro hz
  have ht := congrArg (eval 0) (u.end_eqn he' hd (by decide) he)
  simp only [eval_sub,eval_mul,hl,hz,mul_zero,zero_mul,sub_zero,eval_C,
    Nat.cast_one,div_one] at ht
  exact mul_ne_zero (Nat.cast_ne_zero.mpr u.bp.ne') hj ht.symm

end J2.Section
