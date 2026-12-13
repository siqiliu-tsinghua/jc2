module

public import J2.Check.Local
public import J2.Local.Change

/-! # Sparse convolution and local Jacobian rows above two prescribed lower bounds -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

open Check
variable {K : Type*} [Field K] {P Q : Plane K} {a b u v : ℕ}

namespace Window

def pairs (a b u v i j : ℕ) : List (ℕ × ℕ) :=
  (List.range (i+1)).flatMap fun k =>
    (List.range (j+1)).flatMap fun l =>
      if u ≤ b*k+a*l ∧ v ≤ b*(i-k)+a*(j-l) then [(k,l)] else []

theorem flatten {α : Type*} (f : ℕ → List α) (g : α → K) (n : ℕ) :
    (((List.range n).flatMap f).map g).sum =
      ∑ i ∈ Finset.range n, ((f i).map g).sum := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

theorem extract (hp : Bound (inward a b) P (-(u:ℤ)))
    (hq : Bound (inward a b) Q (-(v:ℤ))) (i j : ℕ) (c : ℕ → ℕ → K) :
    ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1),
      c k l * entry P k l * entry Q (i-k) (j-l) =
    ((pairs a b u v i j).map fun d => c d.1 d.2 * entry P d.1 d.2 *
      entry Q (i-d.1) (j-d.2)).sum := by
  simp only [pairs,flatten]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split
  · simp
  · rename_i h
    simp only [List.map_nil,List.sum_nil]
    by_contra hn
    have e := hp _ (mem_support_iff.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
    have f := hq _ (mem_support_iff.mpr (right_ne_zero_of_mul hn))
    rw [wt_inward,idx_left,idx_right,neg_le_neg_iff] at e f
    exact h ⟨by exact_mod_cast e,by exact_mod_cast f⟩

theorem product (hp : Bound (inward a b) P (-(u:ℤ)))
    (hq : Bound (inward a b) Q (-(v:ℤ))) (i j : ℕ) :
    entry (P*Q) i j = ((pairs a b u v i j).map fun d => entry P d.1 d.2 *
      entry Q (i-d.1) (j-d.2)).sum := by
  rw [entry_mul]
  simpa only [one_mul] using extract hp hq i j (fun _ _ => 1)

theorem jacobian (hp : Bound (inward a b) P (-(u:ℤ)))
    (hq : Bound (inward a b) Q (-(v:ℤ))) (E F : ℤ) (i j : ℕ) :
    entry (y K*localJac E F P Q) i j = ((pairs a b u v i j).map fun d =>
      (((E:K)-d.1)*↑(j-d.2:ℕ)-(d.2:K)*((F:K)-↑(i-d.1:ℕ))) *
        entry P d.1 d.2 * entry Q (i-d.1) (j-d.2)).sum := by
  have he : y K*localJac E F P Q = radial E P*(X 1*pderiv 1 Q) -
      (X 1*pderiv 1 P)*radial F Q := by unfold localJac y; ring
  rw [he,entry_sub,entry_mul,entry_mul,← extract hp hq i j
    (fun k l => ((E:K)-k)*↑(j-l:ℕ)-(l:K)*((F:K)-↑(i-k:ℕ)))]
  simp only [entry_euler,entry_radial,idx_right,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Window

end J2
