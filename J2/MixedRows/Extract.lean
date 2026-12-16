module

public import J2.MixedRows.Board

/-! # The tenth-row correction and the exact ranges of the moments -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Residue Fold FoldPlane Sixteen

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {P Q W : Plane K} {J : K}

open FiveRows (Raw RootMoment)
open FiveTable

/-- The correction to the companion starts in row ten. Its contribution
    to the last bracket is in row sixteen, beyond the range used here. -/
theorem tenth (h : Raw P Q W f b J) :
    ∃ D : Plane K, cross 8 18 P D = 2*y K^11*Q ∧
      Agree 16 (cross 12 18 Q D) (3*y K^11*P^2) ∧
      ∀ k m, m ≤ 11 → tab D k m ≠ 0 → cell 10 k m = true := by
  have hn : tab P 0 0 ≠ 0 := by
    rw [← FiveRows.tab_border,h.first,coeff_zero_eq_eval_zero,eval_pow,
      ← coeff_zero_eq_eval_zero,h.base]
    exact pow_ne_zero _ (pow_ne_zero _ h.bn)
  obtain ⟨c,hc⟩ := resolve 10 W hn
  refine ⟨W+launch 10 c P,?_,?_,?_⟩
  · rw [cross_add,show cross 8 18 P (launch 10 c P) = _ from cross_launch P P 8 10 8 c,
      cross_self,launch,mul_zero,add_zero,h.uw]
  · rw [cross_add,h.vw,Agree,add_sub_cancel_left,
      show cross 12 18 Q (launch 10 c P) = _ from cross_launch Q P 12 10 8 c,
      cross_swap,h.uv,launch,show 16 = 10+6 by rfl,pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (diag_dvd _ _) _)
      (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
  intro k m _ ht
  have hd : ¬(k = 10 ∧ m = 10) := by rintro ⟨rfl,rfl⟩; exact ht hc
  rw [tab,entry_add,← tab,← tab,tab_launch] at ht
  have he : 5*k ≤ 72+m := by
    by_cases hw : tab W k m = 0
    · rw [hw,zero_add] at ht
      split at ht
      · have := h.p_all _ _ (right_ne_zero_of_mul ht)
        omega
      contradiction
    exact h.w_all _ _ hw
  apply cell_spec.mpr
  refine .inr (.inr (.inr (.inr ⟨rfl,he,?_,?_,hd⟩)))
  · rintro ⟨rfl,rfl⟩
    simp [h.zero] at ht
  rintro ⟨rfl,rfl⟩
  simp [h.sixth] at ht

theorem twelfth (h : Raw P Q W f b J) :
    square (tab Q) 12 12 = cube (tab P) 12 12 := by
  have he := congrArg (fun R => tab R 12 12) h.relation
  change tab (defect P Q) 12 12 = tab _ _ _ at he
  rw [defect,tab,tab,entry_sub,entry_scale,← tab,← tab,← tab,tab_diag,
    ite_eq_left (by decide),show 12-6 = 6 by rfl,h.sixth,mul_zero,sub_eq_zero,
    pow_succ P 2,sq,sq,tab_mul,tab_mul,
    show tab (P*P) = square (tab P) by funext k m; exact tab_mul ..] at he
  exact he

def trim (S : Series K) (r : ℕ) : Series K :=
  fun k m => if 6*k < precision r+m then S k m else 0

theorem trimmed (h : Raw P Q W f b J) {S : Series K} (hs : RootMoment (tab P) S b r)
    (ht : 6*k < precision r+m) :
    Fold.row (trim S r) (tab P) (coeffs (logWeight 8 r)) k m = 0 := by
  rw [← hs.log _ _ ht]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : tab P (k-a) (m-i) = 0
  · rw [he,mul_zero,mul_zero]
  have := h.p_all _ _ he
  rw [Finset.mem_range] at ha hi
  rw [trim,ite_eq_left (by omega)]

end J2.MixedRows
