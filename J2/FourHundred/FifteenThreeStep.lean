module

public import J2.FourHundred.FifteenThreeFormula

/-! # A five term convolution for nonconstant powers -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}


variable (A B D E F : K[X])

theorem power_one (i : ℕ) : Powers A B D E F 1 i = raw A B D E F i := by
  rw [Powers]
  split
  · rename_i hi
    interval_cases i <;> rfl
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp [Powers]
  intro t ht hn
  rw [Finset.mem_range] at ht
  rw [Powers,ite_eq_right (by omega),mul_zero]

theorem power_two (n i : ℕ) :
    Powers A B D E F (n+2) i =
      A*Powers A B D E F (n+1) (i-2)+B*Powers A B D E F (n+1) (i-3)+
      D*Powers A B D E F (n+1) (i-4)+E*Powers A B D E F (n+1) (i-5)+
      F*Powers A B D E F (n+1) (i-6) := by
  have low (t : ℕ) (ht : t < 2*(n+1)) : Powers A B D E F (n+1) t = 0 := by
    rw [Powers,ite_eq_left ht]
  rw [Powers]
  split
  · rename_i hi
    simp only [low (i-2) (by omega),low (i-3) (by omega),low (i-4) (by omega),
      low (i-5) (by omega),low (i-6) (by omega),mul_zero,add_zero]
  have hv : Powers A B D E F (n+1) 0 = 0 := low _ (by omega)
  by_cases hi : 6 ≤ i
  · have hu : Finset.range 7 ⊆ Finset.range (i+1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hu]
    · simp [Finset.sum_range_succ,raw]
    intro t _ ht
    rw [Finset.mem_range,not_lt] at ht
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm 7]
    simp [raw]
  · interval_cases i <;> simp [Finset.sum_range_succ,raw,hv]

end J2.FourHundred.FifteenThree
