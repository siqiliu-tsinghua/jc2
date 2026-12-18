module

public import J2.Octuple363.Projection
public import J2.Good.Specialize

/-! # The nonzero leading term in characteristic fifty-nine -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {T U : Charts K} {u v : K}


theorem Scheme.left (h : Scheme T) (k : ℕ) (hk : 5 < k) : T 0 k 0 = 0 := by
  by_contra hn
  have hu := h.sparse 0 k 0 (by decide) hn
  simp [Cell] at hu
  omega

theorem Scheme.right (h : Scheme T) (k : ℕ) (hk : 8 < k) : T 1 k 0 = 0 := by
  by_contra hn
  have hu := h.sparse 1 k 0 (by decide) hn
  simp [Cell] at hu
  omega

theorem Scheme.corner (h : Scheme T) : Fold.Head (k := 12) 7 11 (T 0) (T 1) :=
  ⟨h.first,h.second,fun k hk => h.jac k 0 (by decide) (by omega)⟩

private theorem last_term (h : F 0 0 ≠ 0) (hd : ∀ i > d, F i 0 = 0) :
    ∃ i ≤ d, F i 0 ≠ 0 ∧ ∀ j > i, F j 0 = 0 := by
  let s := (Finset.range (d+1)).filter fun i => F i 0 ≠ 0
  obtain ⟨i,hi,hh⟩ := s.exists_max_image id ⟨0,by simp [s,h]⟩
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
  refine ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),hn,?_⟩
  intro j hj
  by_contra hn
  exact (not_le_of_gt hj) (hh j (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := mt (hd j) hn; omega),hn⟩))

variable [CharP K 59]

private theorem equal_int {i j : ℕ} (hi : i < 59) (hj : j < 59) (he : (i:K) = j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (Good.natCast_nonzero (K := K) (by omega : 0 < j-i) (by omega : j-i < 59)
      (by rw [Nat.cast_sub h.le,he,sub_self])).elim
  · exact h
  exact (Good.natCast_nonzero (K := K) (by omega : 0 < i-j) (by omega : i-j < 59)
      (by rw [Nat.cast_sub h.le,he,sub_self])).elim

theorem Scheme.top (h : Scheme T) (ha : Active true T) : T 0 5 0 ≠ 0 := by
  intro hf
  obtain ⟨a,ha',hu,hf'⟩ := last_term (h.first.trans_ne one_ne_zero) h.left
  obtain ⟨b,hb',hv,hg'⟩ := last_term (h.second.trans_ne one_ne_zero) h.right
  have he : a ≠ 5 := by rintro rfl; contradiction
  have hr := h.jac (a+b) 0 (by decide) (by omega)
  simp only [bracket,Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at hr
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega)),Nat.add_sub_cancel_left] at hr
  · have ht := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hv)).resolve_right hu
    unfold Fold.coeffs jacWeight at ht
    push_cast at ht
    have hh : (↑(11*a:ℕ):K) = ↑(7*b:ℕ) := by
      push_cast; linear_combination ht
    have hi := equal_int (by omega : 11*a < 59) (by omega : 7*b < 59) hh
    have hx : a = 0 ∧ b = 0 := by omega
    apply h.inactive (c := true) _ _ (by simp) ha
    · intro k m _ hm
      obtain ⟨rfl,hk⟩ : m = 0 ∧ 0 < k := hm
      exact hf' _ (by omega)
    intro k m _ hm
    obtain ⟨rfl,hk⟩ : m = 0 ∧ 0 < k := hm
    exact hg' _ (by omega)
  intro j _ hj
  rcases lt_or_gt_of_ne hj with hj|hj
  · rw [hg' _ (by omega),mul_zero]
  rw [hf' _ hj,mul_zero,zero_mul]

end J2.Octuple363
