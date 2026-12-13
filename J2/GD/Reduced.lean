module

public import J2.GD.Count
public import J2.GD.Integer

/-!
# Counting zeros of the reduced numerator

A nonintegral exponent forces a zero of the numerator. It cannot
contribute even its integer part to the degree of the denominator.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.GD

def poleOrder (m n i : ℕ) : ℕ := if n ∣ m*i then m*i/n else 0

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {f N D : Polynomial K} {m n : ℕ} {c : K}

theorem Negative.must_vanish (h : Negative m n f N D c) :
    (∑ z ∈ f.roots.toFinset, fractional m n (f.rootMultiplicity z)) ≤ N.natDegree := by
  rw [← degree_sum]
  let s := f.roots.toFinset ∪ N.roots.toFinset
  rw [Finset.sum_subset (show N.roots.toFinset ⊆ s from Finset.subset_union_right)
    (f := fun z => N.rootMultiplicity z)
    (by intro z _ hn; rw [root_mem h.nonzero] at hn; omega)]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (show f.roots.toFinset ⊆ s from Finset.subset_union_left)
    (by intros; exact Nat.zero_le _)) ?_
  apply Finset.sum_le_sum
  intro z _
  unfold fractional
  split_ifs with hd
  · exact Nat.zero_le _
  apply (rootMultiplicity_pos h.nonzero).mpr
  by_contra hz
  exact hd ⟨_,h.at_order hz⟩

theorem Negative.pole_sum (h : Negative m n f N D c) (hr : IsRelPrime N D) :
    D.natDegree ≤ ∑ z ∈ f.roots.toFinset, poleOrder m n (f.rootMultiplicity z) := by
  have hs : D.roots.toFinset ⊆ f.roots.toFinset := by
    intro z hz
    exact (root_mem h.nz).mpr (h.pole hr ((root_mem h.denom).mp hz)).1
  rw [← degree_sum]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs
    (by intros; exact Nat.zero_le _))
  intro z hz
  have he := (h.pole hr ((root_mem h.denom).mp hz)).2
  rw [poleOrder,he,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ h.den]

theorem Negative.reduced_count (h : Negative m n f N D c) :
    (∑ z ∈ f.roots.toFinset, fractional m n (f.rootMultiplicity z)) ≤
      (∑ z ∈ f.roots.toFinset, poleOrder m n (f.rootMultiplicity z))+1 := by
  obtain ⟨U,V,_,_,_,hr,hu⟩ := h.reduce
  exact (hu.must_vanish.trans_eq (hu.degree hr)).trans (Nat.succ_le_succ (hu.pole_sum hr))

end J2.GD
