module

public import J2.Opposite.Cover
public import J2.GD.Reduced

/-!
# An integral pole must be supported at an actual root

For p = 1 the character condition at zero is vacuous. When that
order is zero and at least two other centres occur, the denominator
has a genuine pole elsewhere.
-/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.Opposite

def Label.occupied (l : Label) : Bool :=
  decide (l.e ≠ 0 ∨ l.orders.length ≤ 1) ||
    l.orders.any fun i => decide (l.w ∣ (l.k-l.p)*i)

def Label.reduced (l : Label) : Bool :=
  let m := l.k-l.p
  decide (GD.fractional m l.w l.e + l.p*(l.orders.map (GD.fractional m l.w)).sum ≤
    GD.poleOrder m l.w l.e + l.p*(l.orders.map (GD.poleOrder m l.w)).sum+1)

def marks (A B D c : ℕ) := (labels A B D c).filter (fun l => l.occupied && l.reduced)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {r s A B p k w : ℕ} {a : K} {L : Polynomial K}

omit [CharZero K] in
theorem proper_mass (h : L ≠ 0) (hl : 1 < (masses L).length) (z : K) :
    L.rootMultiplicity z < L.natDegree := by
  have ht := masses_total L
  have len := List.length_le_sum_of_one_le (masses L) (fun _ => masses_pos h)
  by_cases hz : 0 < L.rootMultiplicity z
  · have hm := (masses_mem L).mpr ⟨z,(GD.root_mem h).mpr hz,rfl⟩
    have he := (List.perm_cons_erase hm).sum_eq
    rw [List.sum_cons] at he
    have hle := List.length_le_sum_of_one_le ((masses L).erase (L.rootMultiplicity z))
      (fun _ hi => masses_pos h (List.mem_of_mem_erase hi))
    rw [List.length_erase_of_mem hm] at hle
    omega
  omega

theorem Edge.occupied (h : Edge P Q H r s A B p k w a) (hk : Keller P Q) (hr : 0 < r)
    (o : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label).occupied = true := by
  simp only [Label.occupied,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  refine or_iff_not_imp_left.mpr ?_
  push Not
  rintro ⟨h₀,hl⟩
  obtain ⟨N,D,he,_⟩ := h.clock hk hr
  have hf : ∀ z : K, (row H).rootMultiplicity z ≠ (row H).natDegree := by
    intro z
    by_cases hz : z = 0
    · rw [hz,h.degree]; exact h.gap.ne
    rw [o.order hz,o.total]
    exact ((proper_mass o.ne hl _).trans_le
      ((Nat.le_mul_of_pos_left _ h.pp).trans (Nat.le_add_left _ _))).ne
  obtain ⟨z,hz,hd⟩ := he.integral hf
  have hn : z ≠ 0 := fun h => by rw [h,h₀] at hz; omega
  rw [o.order hn] at hz hd
  exact ⟨_,(masses_mem _).mpr ⟨_,(GD.root_mem o.ne).mpr hz,rfl⟩,hd⟩

theorem Edge.reduced (h : Edge P Q H r s A B p k w a) (hk : Keller P Q) (hr : 0 < r)
    (o : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label).reduced = true := by
  obtain ⟨N,D,he,_⟩ := h.clock hk hr
  have hc := he.reduced_count
  rw [o.sum (GD.fractional _ _) (GD.fractional_zero _ _),
    o.sum (GD.poleOrder _ _) (by simp [GD.poleOrder])] at hc
  simp only [Label.reduced,decide_eq_true_eq,masses_sum]
  exact hc

end J2.Opposite
