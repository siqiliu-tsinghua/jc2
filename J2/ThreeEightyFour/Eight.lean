module

public import J2.ThreeEightyFour.Table
public import J2.ThreeThirtyNine.Eight
public import J2.Path.RowSite

/-! # The pole bound at both horizontal centres of mass 56 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track12 (g : Routed P Q H z 2 3 112 16 56 16 4 1 8 3 8 ⟨56,8,[]⟩) : False := by
  have hs : rowSites (afterNine 384 384) 2 3 112 16 56 =
      [(⟨56,16,4,1,8,3,8⟩, ⟨56,8,[]⟩)] := by
    rw [to384]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply h.uniform_poles (by decide : 7*16 ≤ 112) (by decide : 21+112 < 21*7)
  intro t ht
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 384) (hi := 384) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  rw [← he]
  exact ThreeThirtyNine.eight_pole q.toBranch

end J2.ThreeEightyFour
