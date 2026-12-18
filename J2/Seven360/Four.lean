module

public import J2.ThreeSixty.Table
public import J2.TwoEightyEight.Nine

/-! # Four heavy horizontal sites of order twenty-eight -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V : Plane K} {z a J : K} {f W : Polynomial K}

open Sieve

theorem track8 (g : Routed P Q H z 2 3 112 8 28 8 4 1 4 3 7 ⟨28,4,[]⟩) : False := by
  have hc := g.centered
  obtain ⟨T,h⟩ := hc.toNormal.horizontal_data
  apply h.weighted_poles (k := 14) (by decide) (n := 28) (p := 3) (by decide)
  intro t ht R W hp hr hd
  obtain ⟨L,w,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site hc (by decide) ht (lo := 360) (hi := 360) (by decide) (by decide)
  have hs : (rowSites (afterNine 360 360) 2 3 112 8 28).all (fun t =>
      decide (t.1 = Edge.mk 28 8 4 1 4 3 7 ∧ t.2.endpoint = 28)) = true := by
    rw [to360]
    decide +kernel
  have hv := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  simp only [Edge.mk.injEq,he] at hv
  rcases hv with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hm⟩
  obtain ⟨hz,hl⟩ := q.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨hn,hx⟩ := Seven.four q.toBranch (by decide) hz hl hp hr hd
  exact ⟨hn,by norm_num at hx ⊢; omega⟩

end J2.Seven360
