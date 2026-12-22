module

public import J2.Twenty345.Matrix
public import J2.Minors.RankOne

/-! # Simultaneous occupancy of all triple and double roots -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial Minors Poles Residue MomentOrder
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K}

abbrev Moments (P Q : Plane K) (T : ℕ → Plane K) :=
  ∀ j, Residue.Table P (y K^j*Q) (T j) 40 (j+60) 6

theorem bound (h : Twenty P Q R f J) (ht : Moments P Q T) (n : ℕ) :
    (principalDet (forward T 40) (n+1)).natDegree ≤ 5*(n+1)+(n+1)*(n+1)/4 := by
  have hw : Residue.Table P Q R 40 60 6 := h.table
  have hs : Source (invert 6 40 P) (invert 6 60 Q) 230 345 2 :=
    hw.source h.source (by decide) (by decide) (by decide)
  apply principal_degree hw ht (by decide) (k := 126) rfl (ratio_of_source hs) (by decide)
    (N := (n+1)*126+(n+1)*n*6) (by rw [principal_indices])
  have hh := Nat.mod_lt ((n+1)*(n+1)) (by decide : 0 < 4)
  have he := Nat.mod_add_div ((n+1)*(n+1)) 4
  zify at he hh
  push_cast
  linarith only [he,hh]

namespace Input
variable (h : Input P Q R f J)
include h

theorem sharp (ht : Moments P Q T) {n : ℕ}
    (hn : 2*(group f 3).card+(group f 2).card = n+1) :
    Sharp (principalDet (forward T 40) (n+1)) (15*(group f 3).card+7*(group f 2).card) := by
  obtain ⟨α,hα⟩ := h.marks
  have hd : Disjoint (group f 3) (group f 2) := by
    rw [Finset.disjoint_left]
    intro x hx ht
    rw [mem_group (by decide : 0 < 3)] at hx
    rw [mem_group (by decide : 0 < 2)] at ht
    omega
  have hc := Finset.card_union_of_disjoint hd
  have he := hα.sharp h (show (group f 3 ∪ group f 2).card+(group f 3).card = n+1 by omega)
    (forward_table ht)
  rwa [hc,Nat.add_sub_cancel_left] at he

theorem budget {n : ℕ} (hn : 2*(group f 3).card+(group f 2).card = n+1) :
    15*(group f 3).card+7*(group f 2).card ≤ 5*(n+1)+(n+1)*(n+1)/4 := by
  choose T hT using moment_table h.table (by decide) (by decide)
  exact (le_natDegree_of_ne_zero (h.sharp hT hn).2).trans (bound h.toData hT _)

/-- With four triples the eighth and ninth minors have room for at most
56 and 65 steps, respectively. The corresponding lower bounds are 60 and 67. -/
theorem four (ht : (group f 3).card = 4) : 2 ≤ (group f 2).card := by
  by_contra! hl
  rcases (show (group f 2).card = 0 ∨ (group f 2).card = 1 by omega) with hd|hd
  · have := h.budget (n := 7) (by omega)
    omega
  have := h.budget (n := 8) (by omega)
  omega

/-- Match the order and the degree bound before specializing the size of the minor. -/
private theorem attain (ht : Moments P Q T) {n d i : ℕ}
    (hn : 2*(group f 3).card+(group f 2).card = n+1)
    (hd : n+1 = d) (hi : 15*(group f 3).card+7*(group f 2).card = i)
    (hu : 5*d+d*d/4 ≤ i) :
    Sharp (principalDet (forward T 40) d) i ∧
    (principalDet (forward T 40) d).natDegree = i := by
  subst d
  have he := h.sharp ht hn
  rw [hi] at he
  exact ⟨he,le_antisymm ((bound h.toData ht n).trans hu) (le_natDegree_of_ne_zero he.2)⟩

theorem ten (ht : Moments P Q T) (h₃ : (group f 3).card = 5) (h₂ : (group f 2).card = 0) :
    Sharp (principalDet (forward T 40) 10) 75 ∧
    (principalDet (forward T 40) 10).natDegree = 75 :=
  h.attain ht (n := 9) (d := 10) (i := 75) (by omega) rfl (by omega) (by decide)

end Input
end J2.Twenty345
