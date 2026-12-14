module

public import J2.Ninefold.Layout

/-! # The two nonzero positions carrying opposite signed weights -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m n : K → ℕ} {a b c : K}

abbrev w (m n : K → ℕ) (a : K) := weight m n 0 a

def term (m n : K → ℕ) (a : K) := ((w m n a/11:ℤ):K)*a

omit [Field K] in
theorem two_sum (m : K → ℕ) (ha : a ∈ s) (hb : b ∈ s) (hn : a ≠ b) :
    m a+m b ≤ ∑ i ∈ s, m i := by
  have he := Finset.sum_le_sum_of_subset (f := m) (show {a,b} ⊆ s by simp [Finset.insert_subset_iff,ha,hb])
  simpa [hn] using he

omit [Field K] in
theorem three_sum (m : K → ℕ) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    m a+m b+m c ≤ ∑ i ∈ s, m i := by
  have he := Finset.sum_le_sum_of_subset (f := m) (show {a,b,c} ⊆ s by simp [Finset.insert_subset_iff,ha,hb,hc])
  simpa [hab,hac,hbc,add_assoc] using he

theorem neg_size {m n : ℕ} (hd : (11:ℤ) ∣ 2*n-3*m+0) (hl : (2:ℤ)*n-3*m+0 < 0) : 5 ≤ m := by
  by_contra! h
  interval_cases m <;> omega

namespace Layout
variable (h : Layout s m n)
include h

theorem total : (∑ a ∈ s, w m n a) = 0 := by
  simp only [w,weight,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_ite_eq',h.origin,ite_true,← Nat.cast_sum,h.first,h.second]
  norm_num

theorem off_axis : ∃ a ∈ s, a ≠ 0 ∧ w m n a ≠ 0 := by
  by_contra! hh
  have he := h.total
  rw [Finset.sum_eq_single_of_mem 0 h.origin hh] at he
  obtain ⟨a,ha,hn⟩ := h.nonzero
  by_cases hz : a = 0
  · subst a; exact hn he
  exact hn (hh a ha hz)

theorem one_negative (ha : a ∈ s) (hb : b ∈ s) (ha' : a ≠ 0) (hb' : b ≠ 0)
    (hl : w m n a < 0) (hr : w m n b < 0) : a = b := by
  by_contra hn
  have hm := (two_sum m ha hb hn).trans_eq h.first
  have h₁ := h.divisible a ha
  have h₂ := h.divisible b hb
  simp only [w,weight,ite_eq_right ha',ite_eq_right hb'] at h₁ h₂ hl hr
  have := neg_size h₁ hl
  have := neg_size h₂ hr
  omega

theorem one_positive (ha : a ∈ s) (hb : b ∈ s) (ha' : a ≠ 0) (hb' : b ≠ 0)
    (hl : 0 < w m n a) (hr : 0 < w m n b) : a = b := by
  by_contra hn
  have hm := (two_sum n ha hb hn).trans_eq h.second
  have h₁ := h.divisible a ha
  have h₂ := h.divisible b hb
  simp only [w,weight,ite_eq_right ha',ite_eq_right hb'] at h₁ h₂ hl hr
  omega

variable [CharP K 11]

theorem term_ne (ha : a ∈ s) (hz : a ≠ 0) (hn : w m n a ≠ 0) : term m n a ≠ 0 := by
  have hm := (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) ha).trans_eq h.first
  have hn' := (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) ha).trans_eq h.second
  obtain ⟨k,hk⟩ := h.divisible a ha
  refine mul_ne_zero ?_ hz
  rw [Ne,CharP.intCast_eq_zero_iff _ 11]
  simp only [w,weight,ite_eq_right hz] at hk hn ⊢
  omega

theorem opposite : ∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ w m n a < 0 ∧ 0 < w m n b := by
  obtain ⟨a,ha,hz,hn⟩ := h.off_axis
  obtain ⟨b,hb,hd,he⟩ : ∃ b ∈ s, b ≠ a ∧ term m n b ≠ 0 := by
    by_contra! hh
    exact h.term_ne ha hz hn ((Finset.sum_eq_single_of_mem a ha hh).symm.trans h.moment)
  obtain ⟨hw,hb'⟩ := mul_ne_zero_iff.mp he
  have hn' : w m n b ≠ 0 := by intro hp; simp [hp] at hw
  rcases lt_or_gt_of_ne hn with hl|hl <;> rcases lt_or_gt_of_ne hn' with hr|hr
  · exact (hd (h.one_negative hb ha hb' hz hr hl)).elim
  · exact ⟨a,ha,b,hb,hz,hb',hl,hr⟩
  · exact ⟨b,hb,a,ha,hb',hz,hr,hl⟩
  · exact (hd (h.one_positive hb ha hb' hz hr hl)).elim

end Layout

end J2.Ninefold
