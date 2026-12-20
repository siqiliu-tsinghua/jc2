module

public import J2.Five400.Truncate
public import J2.Five400.Sparse
public import J2.Check.Local

/-! # The low variations of a sparse terminal pair -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}




variable {h : K}

def leftEdge (h : K) : ℕ → K
  | 1 => 3*h+3
  | 5 => 3
  | 9 => 1
  | _ => 0

def rightEdge (h : K) : ℕ → K
  | 0 => 4*h+8/3
  | 4 => 4*h+6
  | 8 => 4
  | 12 => 1
  | _ => 0

structure Variation (U V T : Plane K) (f : K[X]) (h J : K) extends Strip U V T f where
  root : 6*h^2 = 1
  small : ∀ j, entry U 0 j = leftEdge h j
  large : ∀ j, entry V 0 j = rightEdge h j
  first : ∀ i < 4, ∀ j > 9, entry U i j = 0
  second : ∀ i < 4, ∀ j > 12, entry V i j = 0
  eqn : localJac 3 4 U V = MvPolynomial.C J

private theorem low_rows_bound {k : ℕ} (hu : Bound (dir (-1) 5) U (5*k)) :
    ∀ i < 4, ∀ j > k, entry U i j = 0 := by
  intro i hi j hj
  by_contra hn
  have he := hu _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at he
  omega

theorem variation [CharZero K] [IsAlgClosed K]
    (hu : Bound (dir (-1) 5) U 45) (hv : Bound (dir (-1) 5) V 60)
    (hl : Leading (border U) (border V) 1 1 J)
    (hr : ∀ i < 4, AtIndex U V 9 64 i (f.coeff i))
    (hs : ∀ i < 4, AtIndex U (y K*V) 9 64 i 0)
    (he : localJac 3 4 U V = MvPolynomial.C J) :
    ∃ T h, Variation U V T f h J := by
  obtain ⟨T,ht⟩ := strip hu hv hl.pair.da hr hs
  obtain ⟨h,hh,ha,hb⟩ := hl.sparse
  have h₁ : ∀ i < 4, ∀ j > 9, entry U i j = 0 := low_rows_bound (by norm_num; exact hu)
  have h₂ : ∀ i < 4, ∀ j > 12, entry V i j = 0 := low_rows_bound (by norm_num; exact hv)
  refine ⟨T,h,ht,hh,?_,?_,h₁,h₂,he⟩
  · intro j
    rw [← coeffX_coeff,coeffX_zero,ha]
    by_cases hj : j ≤ 9
    · interval_cases j <;> norm_num [small,leftEdge]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ j by omega)
      rw [add_comm]
      rfl
  · intro j
    rw [← coeffX_coeff,coeffX_zero,hb]
    by_cases hj : j ≤ 12
    · interval_cases j <;> norm_num [large,rightEdge]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ j by omega)
      rw [add_comm]
      rfl

namespace Variation

variable (d : Variation U V T f h J)
include d

theorem high (i j : ℕ) (hj : j > 4) : entry T i j = 0 := by
  rw [← slice_coeff,d.height.slice_zero (by omega),coeff_zero]

theorem jac (i j : ℕ) :
    (∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+2),
      ((3-(k:K))*↑(j+1-l:ℕ)-(l:K)*(4-↑(i-k:ℕ))) *
        entry U k l * entry V (i-k) (j+1-l)) =
    if i = 0 ∧ j = 0 then J else 0 := by
  have he : y K*localJac 3 4 U V =
      radial 3 U*(MvPolynomial.X 1*MvPolynomial.pderiv 1 V) -
      (MvPolynomial.X 1*MvPolynomial.pderiv 1 U)*radial 4 V := by unfold localJac y; ring
  have hr : entry (y K*localJac 3 4 U V) i (j+1) = if i = 0 ∧ j = 0 then J else 0 := by
    rw [d.eqn,← slice_coeff,slice_y_mul,slice_coeff]
    simpa [eq_comm] using entry_monomial J 0 0 i j
  rw [← hr,he,entry_sub,entry_mul,entry_mul]
  simp only [Check.entry_euler,Check.entry_radial,idx_right,← Finset.sum_sub_distrib,
    Int.cast_ofNat]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem source [CharZero K] : J = -4*(3*h+3)*(4*h+8/3) := by
  have e := d.jac 0 0
  norm_num [Finset.sum_range_succ,d.small,d.large,leftEdge,rightEdge] at e
  linear_combination -e


theorem constantRow :
    entry T 0 4 = 1 ∧ entry T 0 3 = 0 ∧ entry T 0 2 = 0 ∧ entry T 0 1 = 0 ∧
    entry T 0 0 = 1 := by
  have e4 := d.row 0 (by decide) 12 (by decide)
  norm_num [entry_mul,Finset.sum_range_succ,d.small,d.large,leftEdge,rightEdge,
    d.high] at e4
  have e3 := d.row 0 (by decide) 11 (by decide)
  norm_num [entry_mul,Finset.sum_range_succ,d.small,d.large,leftEdge,rightEdge,
    d.high] at e3
  have e2 := d.row 0 (by decide) 10 (by decide)
  norm_num [entry_mul,Finset.sum_range_succ,d.small,d.large,leftEdge,rightEdge,
    d.high] at e2
  have e1 := d.row 0 (by decide) 9 (by decide)
  norm_num [entry_mul,Finset.sum_range_succ,d.small,d.large,leftEdge,rightEdge,
    d.high] at e1
  have e0 := d.row 0 (by decide) 8 (by decide)
  norm_num [entry_mul,Finset.sum_range_succ,d.small,d.large,leftEdge,rightEdge,
    d.high,← e4] at e0
  exact ⟨e4.symm,e3.symm,e2.symm,e1.symm,by linear_combination -e0⟩

end Variation

end J2.Five400
