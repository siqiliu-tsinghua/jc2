module

public import J2.ThreeHundred.Table
public import J2.ElevenLink.Local
public import J2.Residue.SingleSeries
public import J2.Path.RowSite

/-! # The unique horizontal pole on the three tracks of ratio three to four -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem tenth (g : Routed P Q H z 3 4 60 15 42 15 3 1 3 2 11 ⟨42,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hu : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 15 := by
    intro t ht
    by_contra! hm
    obtain ⟨_,_,_,_,_,_,_,_,_,path,_,he,hp⟩ :=
      h.row_site g.centered (by decide) hm (lo := 300) (hi := 300) (by decide) (by decide)
    have hs : (rowSites (afterNine 300 300) 3 4 60 15 42).all
        (fun x => decide (18 < x.2.endpoint)) = true := by
      rw [to300]
      decide +kernel
    have hl := of_decide_eq_true (List.all_eq_true.mp hs _ hp)
    have hh := Cover.two_orders h.ne ht
    rw [h.order_zero g.centered,h.degree] at hh
    change 18 < path.endpoint at hl
    change (row T).rootMultiplicity t + 42 ≤ 60 at hh
    omega
  obtain ⟨U,V,B,W,J,hf,hw,_,he⟩ := single_series g.toBranch h hu (by decide)
    (N := 40) (by decide) (e := 6) rfl (w := 4) (by decide) (.inl (by decide))
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  exact ElevenLink.third hf ⟨by decide,hz,hl⟩ hw (he 3 (by decide) (by decide))

end J2.ThreeHundred
