module

public import J2.SixOrbits.Test
public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # Excluding both mass distributions on the sixfold column in (225,300) -/

@[expose] public section
noncomputable section
namespace J2.SixOrbits
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}

theorem impossible (h : Branch P Q H z 75 3 4 60 15 5 1 15 4 6) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have ht : ((Sieve.Edge.mk 60 15 5 1 15 4 6).corners 3 4).all (fun p =>
      p.2.all fun j => decide (j ≤ 3 ∨ j = 6)) = true := by decide +kernel
  have hl := List.all_eq_true.mp ht _ (h.corners ho hz)
  refine Column.impossible ⟨g,fun t => ?_⟩
    (by rw [hh.order (pow_ne_zero 5 h.root_ne),pow_one,hz])
  by_cases hn : t = 0
  · subst t
    have := (Cover.positive_zero h).2
    omega
  rw [hh.order hn,pow_one]
  by_cases hu : L.rootMultiplicity t ≤ 3
  · exact Or.inl hu
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hl _ hm)

end J2.SixOrbits
