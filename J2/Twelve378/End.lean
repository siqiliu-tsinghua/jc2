module

public import J2.Twelve378.Nine
public import J2.Poles.OriginSquare

/-! # The twelvefold center on the last degree 378 horizontal edge -/

@[expose] public section
noncomputable section
namespace J2.Twelve378
open Polynomial Poles Residue
open scoped Classical

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H U V R : Plane K} {f g L : K[X]}
    {a b z t u v J α β : K} {i j k l e m n N : ℕ}

theorem Opening.eleven (s : Opening P Q U V H L 38 11 28 1)
    (hv : Value P Q 24 384 45 0) : False := by
  obtain ⟨α,β,J,h,hv⟩ := s.child hv (n := 1) rfl
  have hL : L.natDegree ≤ 1 := by rw [← Opposite.masses_total,s.mass]; decide
  obtain ⟨w,hs,hw⟩ := AtIndex.root_sum (r := 2) (m := 12) hv (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  apply s.orbits.square_nonzero hL (A := 6) (show J/11 ≠ 0 by simp [h.jn]) _ hs
  intro z hz
  have hr := s.orbits.linear_order hL hz
  have hh := hw z hz
  rw [hr] at hh
  have he := (h.chart hr (by decide)).simple_square (d := 11) (α := 1) (β := 1)
    (by rw [map_one,one_mul,h.first]) (by rw [map_one,one_mul,h.second]) h.equation
    hr (by decide +kernel) (by decide) rfl rfl (by decide) (by decide) hh
  simpa using he

theorem Base.exclude (h : Base P Q f J) (hp : Level (dir 1 8) P 42) : False := by
  obtain ⟨U,V,g,hl⟩ := h.lower (by decide) hp
  have hv := g.missing hl
  obtain ⟨_,_,_,_,_,_,_,_,s⟩ := g.resolve
  rcases s.options with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact s.nine hv
  exact s.eleven hv

theorem exclude (g : Routed P Q H z 2 3 105 21 105 21 7 1 42 6 12 ⟨105,7,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,hp⟩ := input g.toBranch
  exact h.exclude hp

end J2.Twelve378
