module

public import J2.ThreeHundred.Eleven
public import J2.ThreeSixty.Table
public import J2.Residue.RowPoles
public import J2.Residue.AtFace
public import J2.Path.RowSite

/-! # An elevenfold point on two horizontal centres or behind an intermediate edge -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
variable {A : K[X]}

private theorem eleven_pole (h : Branch P Q H z 120 2 3 45 15 4 1 15 3 11)
    (hp : Top (axis 1) P 30) (hr : Fraction P Q 30 A R) (hd : A*slice P 30 ≠ 0) :
    slice R 29 ≠ 0 ∧ (A*slice P 30).rootMultiplicity 0 ≤ (slice R 29).rootMultiplicity 0+3 := by
  obtain ⟨U,V,T,S,J,hf,hw,hb,hx⟩ := h.face_piece hp (by decide) (e := 19)
    rfl (N := 120) (by decide) hr
  have ho := (GD.unit_order h.col_ne _).trans h.col_order
  have ht (t : K) (hn : t ≠ z^4) : (GD.unitLeading (col H)).rootMultiplicity t ≤ 4 := by
    have hh := Cover.two_orders hf.monic.ne_zero hn
    rw [ho,hf.degree] at hh
    omega
  obtain ⟨lo,hi⟩ := TwoTwentyFive.eleven hf hw hb (by decide) ho ht
  have hd' : X^16 ∣ slice S 29 := X_pow_dvd_iff.mpr fun i hi => by rw [slice_coeff]; exact lo i hi
  have hn : (slice S 29).coeff 16 ≠ 0 := by rw [slice_coeff]; exact hi
  obtain ⟨hn',hu⟩ := hx.ramified_order (by decide) hd (by decide : 16 < 120) hd' hn
  exact ⟨hn',by norm_num at hu; omega⟩

open Sieve

theorem twoElevens (g : Routed P Q H z 2 3 105 15 45 15 4 1 15 3 11 ⟨45,5,[]⟩) : False := by
  have hs : (rowSites (afterNine 360 360) 2 3 105 15 45).all (fun w =>
      decide (w.1 = Sieve.Edge.mk 45 15 4 1 15 3 11 ∧ w.2.endpoint = 45)) = true := by
    rw [to360]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply h.uniform_poles (k := 7) (n := 22) (by decide) (by decide)
  intro t ht R W hp hr hd
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 360) (hi := 360) (by decide) (by decide)
  have hv := of_decide_eq_true (List.all_eq_true.mp hs _ hm)
  simp only [Sieve.Edge.mk.injEq,he] at hv
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hx⟩ := hv
  obtain ⟨hn,hq⟩ := eleven_pole q.toBranch hp hr hd
  exact ⟨hn,by norm_num; omega⟩

theorem nextEleven (g : Routed P Q H z 2 3 90 30 55 25 5 2 15 3 11 ⟨70,10,[(⟨70,30,3,1,10⟩,[5])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 25+1*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q L 2 3 120 70 30 55 25 3 1 5 20 2 at s
  obtain ⟨U,V,J,h,hp,hq,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 1) (t := 3)
    (i := 21) (e := 23) (j := 16) (N := 120) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero h hp hq hz (l := 5)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (a := 1) (by decide) (by decide)
  exact (TwoTwentyFive.eleven_value (h.chart hx (by decide)) hv).2 rfl rfl

end J2.ThreeSixty
