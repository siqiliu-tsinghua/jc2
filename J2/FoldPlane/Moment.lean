module

public import J2.FoldPlane.Log

/-! # The first two columns of the fourth moment match the same square root -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}
variable {S F : Series K}

open Sixteen

structure Moment (F S : Series K) (b : K) (n : ℕ) : Prop where
  base : S 0 0 = b^n
  sparse : ∀ k m, S k m ≠ 0 → k ≤ n ∧ m ≤ 6*k
  log : ∀ k m, k ≤ n+1 → m ≤ 6 → 6*k < precision n+m →
    Fold.row S F (coeffs (logWeight 8 n)) k m = 0

theorem Moment.off (h : Moment F S b n) (i : ℕ) (hi : 0 < i) : S 0 i = 0 :=
  not_ne_iff.mp fun hh => by have := h.sparse _ _ hh; omega

theorem first_column {A : Plane K} (ha : Agree 3 P (A^2)) (h : Sparse P Q W)
    (hb : tab A 0 0 ≠ 0) [CharZero K] :
    tab P 0 0 = tab A 0 0^2 ∧ (∀ i, 0 < i → i < 3 → tab A 0 i = 0) ∧
    ∀ i, i < 3 → tab P 1 i = 2*tab A 0 0*tab A 1 i := by
  have he (k i : ℕ) (hi : i < 3) : tab P k i =
      Fold.row (tab A) (tab A) (coeffs (fun _ _ _ _ => 1)) k i := by
    rw [tab,ha.entry_eq hi,sq,← tab,tab_mul]
  have hp (i : ℕ) (hi : 0 < i) (hi' : i < 3) : tab P 0 i = 0 :=
    not_ne_iff.mp fun hh => by have := h.p _ _ (by omega) hh; omega
  have hm := he 0 1 (by decide)
  have hn := he 0 2 (by decide)
  rw [hp 1 (by decide) (by decide)] at hm
  rw [hp 2 (by decide) (by decide)] at hn
  norm_num [Fold.row,Fold.coeffs,Finset.sum_range_succ] at hm hn
  have h₁ : tab A 0 1 = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination -hm/2
  have h₂ : tab A 0 2 = 0 := by
    rw [h₁] at hn
    apply mul_left_cancel₀ hb
    linear_combination -hn/2
  refine ⟨?_,?_,?_⟩
  · rw [he 0 0 (by decide)]
    norm_num [Fold.row,Fold.coeffs,sq]
  · intro i hi hi'
    interval_cases i <;> assumption
  intro i hi
  rw [he 1 i hi]
  interval_cases i <;> norm_num [Fold.row,Fold.coeffs,Finset.sum_range_succ,h₁,h₂] <;> ring

theorem Moment.square [CharZero K] {A : Plane K} (g : Moment (tab P) S b 4)
    (ha : Agree 3 P (A^2)) (h : Sparse P Q W) (hb : tab A 0 0 = b^4) (hn : b ≠ 0) :
    ∀ i, i < 3 → S 1 i = tab A 1 i := by
  have hv := hb.trans_ne (pow_ne_zero 4 hn)
  obtain ⟨he,_,hf⟩ := first_column ha h hv
  have hp (i : ℕ) (hi : 0 < i) (hi' : i < 3) : tab P 0 i = 0 :=
    not_ne_iff.mp fun hh => by have := h.p _ _ (by omega) hh; omega
  intro i hi
  have ht := g.log 1 i (by decide) (by omega) (by unfold precision; omega)
  rw [hb] at he
  rw [hb] at hf
  apply mul_left_cancel₀ (pow_ne_zero 8 hn)
  interval_cases i <;>
    norm_num [Fold.row,Fold.coeffs,logWeight,Finset.sum_range_succ,g.base,g.off,hp,he,hf] at ht <;>
    linear_combination ht/8

variable [CharZero K]

theorem Moment.move {A : Plane K} (g : Moment (tab P) S b n)
    (ha : Agree 3 P (A^2)) (h : Sparse P Q W) (hb : tab A 0 0 = b^4) (hn : b ≠ 0)
    (hu : Agree 7 U (P+step z*(2*A))) (hs : n ≤ 4) :
    Moment (tab U) (S+spike (if n = 4 then z else 0)) b n := by
  have hv := hb.trans_ne (pow_ne_zero 4 hn)
  obtain ⟨he,ho,hf⟩ := first_column ha h hv
  have hp (i : ℕ) (hi : 0 < i) (hi' : i < 3) : tab P 0 i = 0 :=
    not_ne_iff.mp fun hh => by have := h.p _ _ (by omega) hh; omega
  refine ⟨by simp [spike,g.base],?_,?_⟩
  · intro k m ht
    by_cases hh : S k m = 0
    · simp only [Pi.add_apply,spike,hh,zero_add] at ht
      split at ht
      · split at ht <;> first | contradiction | omega
      contradiction
    exact g.sparse k m hh
  intro k m hk hm ht
  rw [spike_log,row_eq_low hu (by omega : m < 7),slide_log,g.log _ _ hk hm ht]
  by_cases hg : 4 ≤ k ∧ 4 ≤ m
  · have hu' : Agree 4 U P := by
      refine (hu.weaken (by decide)).trans ?_
      rw [Agree,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (step_dvd z) _
    rw [ite_eq_left hg,ite_eq_left hg,show tab U (k-4) (m-4) = tab P (k-4) (m-4) from
      hu'.entry_eq (by omega) _]
    have hc : n = 3 ∧ k = 4 ∧ (m = 5 ∨ m = 6) ∨
        n = 4 ∧ (k = 4 ∧ (m = 4 ∨ m = 5 ∨ m = 6) ∨ k = 5 ∧ m = 6) := by
      unfold precision at ht; omega
    rcases hc with ⟨rfl,rfl,rfl|rfl⟩|⟨rfl,hh⟩
    · norm_num [Fold.row,Fold.coeffs,movedLog,logWeight,Finset.sum_range_succ,g.off,ho]
    · norm_num [Fold.row,Fold.coeffs,movedLog,logWeight,Finset.sum_range_succ,g.off,ho]
    have hx := g.square ha h hb hn
    rcases hh with ⟨rfl,rfl|rfl|rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [Fold.row,Fold.coeffs,movedLog,logWeight,Finset.sum_range_succ,
        g.base,g.off,hp,ho,hx,he,hf,hb] <;> ring
  rw [ite_eq_right hg,ite_eq_right hg,add_zero,add_zero]

end J2.FoldPlane
