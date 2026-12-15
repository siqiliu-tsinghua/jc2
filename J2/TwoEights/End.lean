module

public import J2.TwoEights.Order
public import J2.Residue.Ceiling
public import J2.Residue.AtFace
public import J2.Path.Apply

/-! # Excluding the last crossing of degree 297 by its third-order pole -/

@[expose] public section
noncomputable section
namespace J2.TwoEights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem orders (h : Branch P Q H z 99 2 3 77 22 4 1 11 3 8) :
    (GD.unitLeading (col H)).rootMultiplicity (z^4) = 8 ∧
      ∀ t, (GD.unitLeading (col H)).rootMultiplicity t ≤ 3 ∨
        (GD.unitLeading (col H)).rootMultiplicity t = 8 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  refine ⟨by rw [hh.order (pow_ne_zero _ h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases ht : t = 0
  · subst t
    have := (Cover.positive_zero h).2
    omega
  rw [hh.order ht,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 3
  · exact .inl hl
  have hc : ((Sieve.Edge.mk 77 22 4 1 11 3 8).corners 2 3).all
      (fun p => p.2.all fun j => decide (j ≤ 3 ∨ j = 8)) = true := by decide +kernel
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc _ (h.corners ho hz)) _ hm)

theorem third (g : Routed P Q H z 2 3 77 22 77 22 4 1 11 3 8 ⟨77,11,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*22:ℕ)) := h.minimal.horizontal h.left
  have hq : Top (axis 1) Q (↑(3*22:ℕ)) := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hn := h.top_orders.1
  have ha := pow_ne_zero n hn
  obtain ⟨U,V,B,W,J,hf,hw,_,hx⟩ := g.toBranch.face_piece hp (by decide)
    (e := 15) rfl (N := 128) (by decide) hr
  obtain ⟨hz,ho⟩ := orders g.toBranch
  obtain ⟨h₁,h₂⟩ := order hf hz ho hw
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) (mul_ne_zero ha hn)
    (by decide : 12 < 128) h₁ h₂
  apply h.single_strict (h.only_center g.centered (by decide)) hr ha h₃
    (k := 3) _ (by decide) (by decide)
  norm_num at h₄
  omega

end J2.TwoEights
