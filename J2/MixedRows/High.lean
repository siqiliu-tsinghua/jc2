module

public import J2.MixedRows.First

/-! # The seventh moment rules out an isolated high row in the outputs -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Fold Sixteen

variable {K : Type*} [Field K] {T : Board K}
    {r k m n : ℕ}

def EarlierRows (T : Board K) (k m : ℕ) := ∀ r ≤ 9, Earlier (T r) k m

namespace Reduced

variable [CharP K 103] (h : Reduced T)
include h

omit [CharP K 103] in
theorem begin_one (r : ℕ) (hr : 0 < r) (hs : r ≤ 9) : T r 0 0 = 1 := by
  rw [h.corner]
  interval_cases r <;> exact Nat.cast_one

omit [CharP K 103] in
theorem relation (hi : EarlierRows T k m) (hm : 0 < m)
    (hr : 0 < r) (hs : r ≤ 7) (ht : 6*k < precision r+m) :
    (8:K)*k*T r k m = r*(k:K)*T 8 k m := by
  have he := h.moments r hr hs k m ht
  rw [isolate _ hm (hi _ (by omega)) (hi _ (by decide)),
    h.begin_one r hr (by omega),h.begin_one 8 (by decide) (by decide)] at he
  norm_num [coeffs,logWeight] at he
  linear_combination he

/-- For column k the moment of exponent k-1 has no entry in column k. -/
theorem high_first (hi : EarlierRows T k m) (hm : 12 ≤ m) : T 8 k m = 0 := by
  by_contra hn
  have hs := cell_spec.mp (h.sparse 8 k m (by simp [Low]) hn)
  have hk : 2 ≤ k ∧ k ≤ 8 := by omega
  have ht := h.relation hi (by omega) (r := k-1) (by omega) (by omega)
    (by unfold precision; omega)
  have he : T (k-1) k m = 0 := by
    by_contra hn'
    have := cell_spec.mp (h.sparse (k-1) k m (by unfold Low; omega) hn')
    omega
  rw [he,mul_zero] at ht
  exact mul_ne_zero (mul_ne_zero (nz (by omega)) (nz (by omega))) hn ht.symm

theorem high_moment (hi : EarlierRows T k m) (hm : 12 ≤ m) (hr : 0 < r) (hs : r ≤ 7) :
    T r k m = 0 := by
  by_contra hn
  have hl := cell_spec.mp (h.sparse r k m (by unfold Low; omega) hn)
  have he := h.relation hi (by omega) hr hs (by omega)
  rw [h.high_first hi hm,mul_zero] at he
  have ha : (8 : K) ≠ 0 := by simpa using nz (K := K) (n := 8) (by decide)
  exact mul_ne_zero (mul_ne_zero ha (nz (by omega))) hn he

theorem high_second (hi : EarlierRows T k m) (hm : 12 ≤ m) : T 9 k m = 0 := by
  by_contra hn
  have hl := cell_spec.mp (h.sparse 9 k m (by simp [Low]) hn)
  have hb : k ≤ 12 ∧ m ≤ 72 := by omega
  have hf := h.high_first hi hm
  by_cases hk : k = m
  · obtain ⟨rfl,rfl⟩ : k = 12 ∧ m = 12 := by omega
    have hx := h.top
    rw [cube_zero (by decide) (hi _ (by decide)) hf,FiveTable.square,
      isolate _ (by decide) (hi _ (by decide)) (hi _ (by decide)),
      h.begin_one 9 (by decide) (by decide)] at hx
    norm_num [coeffs] at hx
    have ha : (2 : K) ≠ 0 := by simpa using nz (K := K) (n := 2) (by decide)
    exact mul_ne_zero ha hn (by linear_combination hx)
  have hx := h.fg k m
  rw [ite_eq_right (by omega),isolate _ (by omega) (hi _ (by decide)) (hi _ (by decide)),
    h.begin_one 8 (by decide) (by decide),hf] at hx
  have ht : (m:K) - k ≠ 0 := by
    rw [← Nat.cast_sub (by omega)]
    exact nz (by omega)
  have ha : (8 : K) ≠ 0 := by simpa using nz (K := K) (n := 8) (by decide)
  apply mul_ne_zero (mul_ne_zero ha ht) hn
  norm_num [coeffs,jacWeight] at hx
  have h' := hx.resolve_right hn
  linear_combination T 9 k m * h'

theorem live : ∃ r k m, 0 < m ∧ m ≤ 11 ∧ T r k m ≠ 0 := by
  by_contra! hz
  obtain ⟨r,k,m,hm,hl,hn⟩ := h.alive
  apply hn
  clear hn
  induction m using Nat.strong_induction_on generalizing r k with
  | h m ih =>
    by_cases he : m ≤ 11
    · exact hz _ _ _ hm he
    induction k using Nat.strong_induction_on generalizing r with
    | h k ik =>
      have hi : EarlierRows T k m := by
        intro s hs a i hh
        rcases hh with ⟨hj,hlt|⟨rfl,hk⟩⟩
        · exact ih _ hlt s a hj (by unfold Low; omega)
        exact ik _ hk s (by unfold Low; omega)
      by_cases hn : T r k m = 0
      · exact hn
      have hh := cell_spec.mp (h.sparse r k m hl hn)
      unfold Low at hl
      rcases show r = 8 ∨ r = 9 ∨ 0 < r ∧ r ≤ 7 by omega with rfl|rfl|⟨hr,hs⟩
      · exact h.high_first hi (by omega)
      · exact h.high_second hi (by omega)
      exact h.high_moment hi (by omega) hr hs

end Reduced

end J2.MixedRows
