module

public import J2.Eightfold.Link
public import J2.Path.SideOrbits
public import J2.Path.Apply

/-! # Three light intermediate triples at slope four -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem track32 (g : Routed P Q H z 2 3 96 24 42 15 3 1 3 2 8
    ⟨78,6,[(⟨78,24,4,1,6⟩,[3, 3, 3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,M,s,ho,he⟩ := hp.head.orbits
  have hh : 24 = 15+1*l := s.rise
  obtain rfl : l = 9 := by omega
  have hm (a : K) (ha : a ≠ 0) : (col L).rootMultiplicity a ≤ 3 := by
    rw [← GD.unit_order s.col_ne a,ho.order ha]
    by_contra! hn
    have hmass := (Opposite.masses_mem M).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (lt_trans (by decide : 0 < 3) hn),rfl⟩
    simp only [he,List.mem_cons,List.not_mem_nil,or_false,or_self] at hmass
    exact hn.not_ge hmass.le
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have ht : Top (axis 1) P (↑(2*24:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*24:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction ht.bound (by decide) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  have h₀ := Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel)
  obtain ⟨hn,hd⟩ := Eightfold.link_bounded g.toBranch s (d := 1) (by decide) rfl rfl
    (SideVanish.light (l := 3) (by decide)) (by decide) (by decide) (by decide)
    h₀ ht hr (mul_ne_zero ha hne) hm
  exact hT.single_strict (hT.only_center g.centered (by decide)) hr ha hn hd (by decide) (by decide)

end J2.Eight360
