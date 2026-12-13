module

public import J2.Eightfold.Wide
public import J2.Path.Crossing
public import J2.Cover.Orbit

/-! # Root profiles of the two relevant columns -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z : K} {g M B : ℕ}

theorem profile (h : Branch P Q H z g 2 3 M B 3 1 3 2 8)
    (hs : M = 42 ∧ B = 15 ∨ M = 33 ∧ B = 12) :
    (GD.unitLeading (col H)).rootMultiplicity (z^3) = 8 ∧
      ∀ t : K, t ≠ z^3 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  have hm (l : ℕ) (hl : l ∈ Opposite.masses L) : l = 8 ∨ l = 1 := by
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show (Sieve.Edge.mk 42 15 3 1 3 2 8).corners 2 3 = [(0,[8,1,1,1,1,1,1])] by
        decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
      simpa [hc.2] using hl
    · rw [show (Sieve.Edge.mk 33 12 3 1 3 2 8).corners 2 3 = [(0,[8,1,1,1])] by
        decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
      simpa [hc.2] using hl
  have hh := h.column_positions ho
  have ht := hh.order (pow_ne_zero 3 h.root_ne)
  rw [pow_one,hz] at ht
  refine ⟨ht,?_⟩
  intro t h'
  by_cases he : t = 0
  · subst t
    have := (Cover.positive_zero h).2
    omega
  have ht' := Cover.two_orders (show GD.unitLeading (col H) ≠ 0 from
    (monic_mul_leadingCoeff_inv h.col_ne).ne_zero) h'
  rw [GD.unit_degree h.col_ne,h.col_degree,ht,hh.order he,pow_one] at ht'
  rw [hh.order he,pow_one]
  by_contra! hn
  have := hm _ ((Opposite.masses_mem L).mpr
    ⟨t,(GD.root_mem hh.ne).mpr (Nat.zero_lt_of_lt hn),rfl⟩)
  omega

theorem exclude171 (h : Branch P Q H z 57 2 3 42 15 3 1 3 2 8) : False := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨ht,hl⟩ := profile h (.inl ⟨rfl,rfl⟩)
  have hs := g.translate (z^3)
  have hc : Column (center (z^3) U) (center (z^3) V)
      ((GD.unitLeading (col H)).comp (X+C (z^3))) j := by
    refine ⟨hs.monic,by rw [hs.degree]; decide,?_,?_,hs.first,hs.second,hs.jn,hs.equation⟩
    · rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,ht]
    · intro t h'
      rw [order_comp g.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C]
      exact hl _ (by simpa using h')
  exact hc.wide (by rw [hs.degree]) (by rw [hs.degree]) (by decide) hs.table (p := 4) (by decide) rfl

end J2.Eightfold
