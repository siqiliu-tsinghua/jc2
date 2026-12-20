module

public import J2.Eightfold.Layers
public import J2.Eightfold.Coordinate

/-! # Finite coefficient rows of a cubic clock -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Clock
open Polynomial Mother

variable {K : Type*} [Field K]

def pack : List K → K[X]
  | [] => 0
  | x :: xs => C x + X * pack xs

theorem pack_bound (xs : List K) : (pack xs).natDegree ≤ xs.length-1 := by
  induction xs with
  | nil => simp [pack]
  | cons x xs h =>
    cases xs with
    | nil => simp [pack]
    | cons y ys =>
      simp only [List.length_cons,Nat.add_sub_cancel] at h ⊢
      rw [pack]
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
      · rw [natDegree_C];omega
      rw [natDegree_X];omega

theorem unpack (xs : List K) (h : pack xs = 0) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [pack] at h
    have hx : x = 0 := by simpa using congrArg (eval 0) h
    rw [hx,map_zero,zero_add] at h
    simpa only [List.forall_mem_cons] using
      And.intro hx (ih ((mul_eq_zero.mp h).resolve_left X_ne_zero))

theorem express {A B : K[X]} (h : A.natDegree = 3) (g : B.natDegree = 4) :
    ∃ a0 a1 a2 a3 b0 b1 b2 b3 b4 : K,
      A = pack [a0,a1,a2,a3] ∧ B = pack [b0,b1,b2,b3,b4] ∧ a3 ≠ 0 ∧ b4 ≠ 0 := by
  refine ⟨A.coeff 0,A.coeff 1,A.coeff 2,A.coeff 3,B.coeff 0,B.coeff 1,B.coeff 2,
    B.coeff 3,B.coeff 4,?_,?_,?_,?_⟩
  · conv_lhs => rw [A.as_sum_range_C_mul_X_pow,h]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pack];ring
  · conv_lhs => rw [B.as_sum_range_C_mul_X_pow,g]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pack];ring
  · rw [← h]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
  · rw [← g]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega))

end J2.Eightfold.Clock
