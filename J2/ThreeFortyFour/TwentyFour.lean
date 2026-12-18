module

public import J2.ThreeFortyFour.Splits
public import J2.CommonRow.Index
public import J2.Path.Apply
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # Two successive splits and incompatible indices in degree 342 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {F : K[X]} {z J : K} {i : ℕ} {x y : ℤ}

private theorem child_index (hi : Index 2 3 6 21 P Q F i) (hz : F.rootMultiplicity 0 = 9)
    (h : Chart (center 0 P) (center 0 Q) 2 3 6 9 9)
    (hp : Grid (center 0 P) 1 5 x) (hq : Grid (center 0 Q) 1 5 y) : i = 16 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,h₀|⟨hlt,T,s,hm⟩⟩ := h.resolve
  · obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
    have he := g.gridEnd t u h₀ hp' hq'
    exact absurd he (by decide +kernel)
  obtain ⟨hp',hq'⟩ := path.grid_both h hp hq
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index hp' hq' t u hlt s hm
  rw [show live 2 3 6 9 9 1 5 9 = [⟨1,4,15,35,5,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,_,hl⟩ := hl
  obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho
    (show 1 ∈ Opposite.masses L by simp [hl])
  have he := hi.exact_of_split hz path g t u s (w := w)
    (by rw [hw]; decide) (by rw [hw]; decide) (by rw [hw]; decide)
  omega

theorem twentyFourBranch {d : ℕ} (b : Branch P Q H z d 2 3 84 30 3 1 6 2 24) : False := by
  obtain ⟨hz,_⟩ := b.single_orbit (l := 3) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,_,h⟩ := Cover.face_coordinates b
  obtain ⟨i,hi⟩ := CommonRow.index h (z := z^3) (by omega) (by omega)
  have hc := h.chart hz (by decide)
  obtain ⟨T,L,t,u,s,h₀,ho,_⟩ := unique_split hc hc.parent_index (by decide +kernel)
    choices24 (by decide)
  obtain ⟨hl,j,hj,hh⟩ := hi.split hz .refl hc t u s (w := 0) (by omega) (by omega)
  have he := child_index hh ho.order_zero (hc.child t u s 0 h₀ (by decide))
    ((grid_one _).zero_child t.first) ((grid_one _).zero_child t.second)
  have hi' : i = 16 := by omega
  have hd := hi.dvd hl 0
  rw [hi'] at hd
  obtain ⟨hp,hq⟩ := Cover.positive_zero b
  obtain ⟨B,hB⟩ := h.clock
  have := hB.no_resonance 0
  omega

theorem twentyFour (b : Routed P Q H z 2 3 84 30 84 30 3 1 6 2 24 ⟨84,3,[]⟩) : False := by
  exact twentyFourBranch b.toBranch

end J2.ThreeFortyFour
