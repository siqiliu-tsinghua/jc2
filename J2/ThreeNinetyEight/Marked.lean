module

public import J2.ThreeNinetyEight.Table
public import J2.Eightfold.Direct
public import J2.Path.RowSite

/-! # The marked eightfold branches above mass 33 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open Sieve Eightfold

theorem track13 (g : Routed P Q H z 2 3 120 12 33 12 3 1 3 2 8 ⟨33,3,[]⟩) : False := by
  have hs : rowSites (afterNine 396 398) 2 3 120 12 33 =
      [(⟨33,12,3,1,3,2,8⟩, ⟨33,3,[]⟩)] := by
    rw [to398]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply marked_places h (by decide : 16+120 < 16*(120/12))
  intro t ht
  obtain ⟨L,a,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 396) (hi := 398) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨by rw [← he]; decide,_,L,a,q.toBranch,mark q.toBranch (by decide) (by decide)
    (by decide +kernel)⟩

end J2.ThreeNinetyEight
