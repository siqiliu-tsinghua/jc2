module

public import J2.Path.SingleOrbit
public import J2.Cluster.Unique
public import J2.Cluster.Normalized
public import J2.Residue.Select
public import J2.Cover.Full

/-! # Common sixfold input to the three branches with primitive large degree seven -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour
open Polynomial Poles Cluster Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {f : Polynomial K} {z J : K} {r i : ℕ}

/-- The three primitive pairs with a sixfold root use the same parent index.
A selected coefficient can be followed through the first split. -/
structure Six (r : ℕ) (P Q R : Plane K) (f : Polynomial K) (J z : K) : Prop extends
    Data r 7 8 3 8 5 P Q R f J where
  root : f.rootMultiplicity z = 6
  light : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 2
  index : f.rootMultiplicity 0 ∣ 2

theorem six (h : Branch P Q H z 32 r 7 24 8 4 1 8 3 6)
    (hc : r = 2 ∨ r = 4 ∨ r = 5) :
    ∃ U V R f J, Six r U V R f J (z^4) := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 2) (by decide)
    (by rcases hc with rfl|rfl|rfl <;> decide +kernel)
  obtain ⟨U,V,R,J,g,_,_⟩ := Cover.full h (γ := 5) rfl (by decide)
  have hh := Cover.positive_zero h
  have ho : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by omega
  exact ⟨U,V,R,_,J,g,hz,hl,by rcases ho with hh|hh <;> simp [hh]⟩

namespace Six

variable (h : Six r P Q R f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem at_six : Chart (center z P) (center z Q) r 7 8 3 6 :=
  h.chart h.root (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem parent : Parent (center z P) r 8 2 :=
  parent_of_order (Nat.zero_lt_of_lt h.left) h.monic.ne_zero h.first h.index _

theorem select {N : ℕ} (hi : i+2*(r*8) < N)
    (ht : ∀ j : ℕ, j ≤ 2 →
      ((↑(r*8:ℕ):ℤ)+i-7*8)*(↑(r*j:ℕ):ℤ) < ↑(r*8:ℕ)) :
    Value (center z P) (center z Q) (r*6) N i (entry R i (r*8-1)) := by
  have h₀ := Nat.zero_lt_of_lt h.left
  have hx (w : K) : (border P).rootMultiplicity w = r*f.rootMultiplicity w := by
    rw [h.first,order_pow h.monic.ne_zero]
  refine (h.table.forward N).select ((hx z).trans (by rw [h.root]))
    (Nat.mul_pos h₀ (by decide)) (Nat.mul_lt_mul_of_pos_left (by decide) h₀)
    hi h.source ?_
  intro t hne _
  rw [hx]
  have hh := h.light t hne
  refine ⟨?_,ht _ hh⟩
  have := Nat.mul_le_mul_left r hh
  omega

end Six

end J2.TwoTwentyFour
