module

public import J2.MixedRows.Projective

/-! # Isolating the first nonzero coefficient of a convolution -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {F G : Series K} {i j : ℕ}

/-- The order first compares the row, then the position inside it. -/
def Before (i j k m : ℕ) := 0 < j ∧ (j < m ∨ j = m ∧ i < k)

def Earlier (F : Series K) (k m : ℕ) := ∀ i j, Before i j k m → F i j = 0

theorem isolate (w : Fold.Kernel K) (hm : 0 < m) (hf : Earlier F k m) (hg : Earlier G k m) :
    Fold.row F G w k m = w 0 0 k m*F 0 0*G k m + w k m 0 0*F k m*G 0 0 := by
  unfold Fold.row
  simp_rw [Finset.sum_range_succ (n := m),Nat.sub_self]
  rw [Finset.sum_add_distrib]
  have he (a : ℕ) :
      (∑ b ∈ Finset.range m, w a b (k-a) (m-b)*F a b*G (k-a) (m-b)) =
        w a 0 (k-a) m*F a 0*G (k-a) m := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm),Nat.sub_zero]
    intro b hb hb'
    rw [Finset.mem_range] at hb
    rw [hf a b (by unfold Before; omega),mul_zero,zero_mul]
  simp_rw [he]
  congr 1
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),Nat.sub_zero]
    intro a ha ha'
    rw [Finset.mem_range] at ha
    rw [hg (k-a) m (by unfold Before; omega),mul_zero]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)),Nat.sub_self]
  intro a ha ha'
  rw [Finset.mem_range] at ha
  rw [hf a m (by unfold Before; omega),mul_zero,zero_mul]

theorem Earlier.before (h : Earlier F k m) (ha : Before i j k m) : Earlier F i j := by
  intro r s hr
  apply h
  unfold Before at *
  omega

theorem Earlier.square (h : Earlier F k m) : Earlier (FiveTable.square F) k m := by
  intro i j hij
  rw [FiveTable.square,isolate _ hij.1 (h.before hij) (h.before hij),h _ _ hij]
  ring

theorem cube_zero (hm : 0 < m) (h : Earlier F k m) (hf : F k m = 0) : cube F k m = 0 := by
  rw [cube,isolate _ hm h.square h,FiveTable.square,isolate _ hm h h,hf]
  ring

end J2.MixedRows
