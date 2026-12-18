module

public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # Detecting a unique heavy root on an integral crossing -/

@[expose] public section
noncomputable section
namespace J2.Branch
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {r s M B g u D c k l : ℕ}

/-- Recover a unique large orbit on a primitive crossing from all
admissible mass lists. The coordinate origin is controlled by the clock. -/
theorem heavy_orbit {v : ℕ} (h : Branch P Q H z g r s M B u v D c k)
    (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ l ∨ i = k)) = true) :
    (∀ t : K, t^v = z^u → (GD.unitLeading (col H)).rootMultiplicity t = k) ∧
    ∀ t : K, t^v ≠ z^u → (GD.unitLeading (col H)).rootMultiplicity t ≤ l := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Opposite.masses_total] at hp
  constructor
  · intro t ht
    have hn : t ≠ 0 := by
      rintro rfl
      rw [zero_pow h.edge.pos.ne'] at ht
      exact pow_ne_zero _ h.root_ne ht.symm
    rw [hh.order hn,ht,hz]
  intro t ht
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hn.trans_lt h₀))
  rw [hh.order he]
  by_contra! hl
  have hm := (Opposite.masses_mem L).mpr ⟨t^v,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  have hx := of_decide_eq_true (List.all_eq_true.mp hp.2 _ hm)
  have hd := Cover.two_orders hh.ne ht
  omega

/-- Recover a unique large root on a primitive integral crossing from all
admissible mass lists. The coordinate origin is controlled by the clock. -/
theorem single_orbit (h : Branch P Q H z g r s M B u 1 D c k)
    (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M B u 1 D c k).corners r s).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ l ∨ i = k)) = true) :
    (GD.unitLeading (col H)).rootMultiplicity (z^u) = k ∧
    ∀ t : K, t ≠ z^u → (GD.unitLeading (col H)).rootMultiplicity t ≤ l := by
  obtain ⟨ho,hl⟩ := h.heavy_orbit h₀ hc
  exact ⟨ho _ (pow_one _),by simpa using hl⟩

end J2.Branch
