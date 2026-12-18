module

public import J2.Seven360.Double.Assemble

/-! # The two centers and their opposite first corrections -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors

variable {Y : ℕ → K[X]} {F : K[X]} {u v : ℕ → K} {β b c : K}

omit [CharZero K] [IsAlgClosed K] in
theorem exact_row (h : At i A c) (hd : A.natDegree ≤ i) : A = C c*X^i := by
  obtain ⟨P,rfl,rfl⟩ := h
  by_cases hn : P = 0
  · simp [hn]
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  rw [← coeff_zero_eq_eval_zero,← eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega),mul_comm]

namespace Global
variable (h : Global F Y z w u v β b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem opposite : w = -z ∧ z ≠ 0 ∧ v 0 = -u 0 := by
  have h₀ := (h.raw 0 (by decide)).coeff
  rw [h.base,coeff_zero] at h₀
  norm_num [major,pole] at h₀
  have hv : v 0 = -u 0 := eq_neg_of_add_eq_zero_left (by linear_combination -h₀)
  have he : (Y 2).natDegree < 4 := (h.bound 2 (by decide)).trans_lt (by decide)
  have hh := (h.raw 2 (by decide)).coeff
  rw [coeff_eq_zero_of_natDegree_lt he] at hh
  have hf : F.eval 0 ≠ 0 := h.zero
  norm_num [major,pole,hv] at hh
  have hu : z^2 = w^2 := by
    apply mul_left_cancel₀ h.left.nz
    linear_combination (hh.resolve_left hf)
  have hw : w = -z := (sq_eq_sq_iff_eq_or_eq_neg.mp hu.symm).resolve_left h.distinct.symm
  exact ⟨hw,fun hz => h.distinct (by rw [hw,hz,neg_zero]),hv⟩

omit [CharZero K] [IsAlgClosed K] in
theorem exact_central (he : w = -z) (j k : ℕ) (hj : j+2*k ≤ 12)
    (hd : limit (j+2*k) ≤ 4+k/2) :
    (central F (z^2) Y j k).eval β =
      F.eval 0^pole (j+2*k)*major z w u v j k*β^(4+k/2) := by
  rw [exact_row (h.shifted he j k hj) ((central_bound h.degree h.bound hj).trans hd),
    eval_mul,eval_C,eval_pow,eval_X]

omit [CharZero K] [IsAlgClosed K] in
theorem opposite_first : v 1 = u 1 := by
  obtain ⟨hw,hz,_⟩ := h.opposite
  have hd := central_bound (c := z^2) h.degree h.bound (j := 1) (k := 2) (by decide)
  have hh := (h.shifted hw 1 2 (by decide)).coeff
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide))] at hh
  norm_num [major,pole,hw] at hh
  apply mul_left_cancel₀ hz
  linear_combination -(hh.resolve_left h.zero)

end Global

end Double

end J2.Seven360
