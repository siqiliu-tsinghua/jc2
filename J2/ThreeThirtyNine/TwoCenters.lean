module

public import J2.ThreeThirtyNine.Table
public import J2.ElevenLink.Local
public import J2.Residue.AtFace
public import J2.Residue.RowPoles
public import J2.Path.RowSite

/-! # The two elevenfold centers have the same third order pole bound -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue ElevenLink Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

private theorem pole (g : Branch P Q H z 84 3 4 33 12 3 1 3 2 11) :
    PoleLimit P Q 36 15 33 := by
  intro R W hp hr hd
  obtain ⟨U,V,T,S,J,h,hw,_,hx⟩ := g.face_piece hp (by decide)
    (e := 6) rfl (N := 40) (by decide) hr
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 1) (by decide) (by decide +kernel)
  have hm : Mark 12 (GD.unitLeading (col H)) (z^3) := ⟨by decide,hz,hl⟩
  have he : X^3 ∣ slice S 35 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact early h hm hw hi
  have hn : (slice S 35).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact third h hm hw
  obtain ⟨hne,hb⟩ := hx.ramified_order (by decide) hd (by decide : 3 < 40) he hn
  exact ⟨hne,by norm_num at hb ⊢; omega⟩

theorem both (g : Routed P Q H z 3 4 72 12 33 12 3 1 3 2 11 ⟨33,3,[]⟩) : False := by
  have hs : rowSites (afterNine 336 339) 3 4 72 12 33 =
      [(⟨33,12,3,1,3,2,11⟩, ⟨33,3,[]⟩)] := by
    rw [to339]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply h.uniform_poles (by decide : 6*12 ≤ 72) (by decide : 15+72 < 15*6)
  intro t ht
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 336) (hi := 339) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  rw [← he]
  exact pole q.toBranch

end J2.ThreeThirtyNine
