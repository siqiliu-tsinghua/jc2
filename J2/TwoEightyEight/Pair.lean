module

public import J2.Path.RowSite
public import J2.TwoEightyEight.Table
public import J2.TwoForty.Thirteenth
public import J2.Residue.RowPoles
public import J2.TwoEightyEight.Eight

/-! # Both heavy centres on the horizontal row of degree 84 -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

theorem third (g : Routed P Q H z 2 3 84 12 24 9 3 1 3 2 8
    ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩) : False := by
  have hs : rowSites (afterNine 288 293) 2 3 84 12 42 =
      [(⟨24,9,3,1,3,2,8⟩, ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩)] := by
    rw [to293]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply h.uniform_poles (by decide : 7*12 ≤ 84) (by decide : 15+84 < 15*7)
  intro t ht R W hp hr hd
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 288) (hi := 293) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨_,_,hh⟩ := q.legs
  obtain ⟨L,l,s⟩ := hh.head.realize
  have hh : 12 = 9+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  have hm := Eightfold.mark q.toBranch (by decide) (by decide) (by decide +kernel)
  obtain ⟨hn,hx⟩ := Eightfold.link q.toBranch s (d := 3) (by decide) rfl rfl
    (SideVanish.light (by decide)) (by decide) (by decide) (by decide) hm hp hr hd
  rw [← he]
  change slice R 23 ≠ 0 ∧ 15*(W*slice _ 24).rootMultiplicity 0 ≤
    15*((slice R 23).rootMultiplicity 0+1)+42
  exact ⟨hn,by norm_num at hx; omega⟩

theorem twelfth (g : Routed P Q H z 3 4 60 12 44 12 4 1 4 3 3
    ⟨44,4,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  refine TwoForty.triples g.toBranch h (by decide) ?_
  intro t ht
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,path,_,he,hm⟩ :=
    h.row_site g.centered (by decide) hn (lo := 288) (hi := 293) (by decide) (by decide)
  have hs : rowSites (afterNine 288 293) 3 4 60 12 44 =
      [(⟨44,12,4,1,4,3,3⟩, ⟨44,4,[]⟩)] := by
    rw [to293]; decide +kernel
  rw [hs,List.mem_singleton,Prod.mk.injEq] at hm
  have hu := Cover.two_orders h.ne ht
  rw [h.degree,h.order_zero g.centered,← he,hm.2] at hu
  exact absurd hu (by decide)

end J2.TwoEightyEight
