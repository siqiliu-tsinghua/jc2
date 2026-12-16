module

public import J2.Eightfold.Link
public import J2.Path.SideOrbits

/-! # The three light orbits above the eightfold centre at degree 306 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEleven
open Polynomial Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

/-- The length-nine side has three separate orbits of mass three.
They are all light, so the eightfold pole reaches the horizontal row. -/
theorem third (g : Routed P Q H z 2 3 78 24 42 15 3 1 3 2 8
    ⟨78,6,[(⟨78,24,4,1,6⟩,[3,3,3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,W,s,ho,hl'⟩ := hp.head.orbits
  have hh : 24 = 15+1*l := s.rise
  have hl : l = 9 := by omega
  subst l
  change PositiveSide P Q L 2 3 102 78 24 42 15 4 1 9 18 3 at s
  have hmass (t : K) (ht : t ≠ 0) : (col L).rootMultiplicity t ≤ 3 := by
    rw [← GD.unit_order s.col_ne,ho.order ht]
    by_contra! hn
    have hm := (Opposite.masses_mem W).mpr ⟨_,(GD.root_mem ho.ne).mpr
      (lt_trans (by decide : 0 < 3) hn),rfl⟩
    rw [hl'] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
    exact (ne_of_gt hn) hm
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have ht := hT.minimal.horizontal hT.left
  have hs := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction ht.bound (by decide) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  have hm := mark g.toBranch (by decide) (by decide) (by decide +kernel)
  obtain ⟨hn,hord⟩ := link_bounded g.toBranch s (d := 1) (by decide) rfl rfl
    (l' := 3) (SideVanish.light (by decide)) (by decide) (by decide) (by decide) hm
    ht hr (mul_ne_zero ha hne) hmass
  exact hT.single_strict (hT.only_center g.centered (by decide)) hr ha hn hord
    (by decide) (by decide)

end J2.ThreeEleven
