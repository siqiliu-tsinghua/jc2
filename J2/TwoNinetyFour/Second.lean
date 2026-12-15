module

public import J2.TwoNinetyFour.Two
public import J2.TwoNinetyFour.Table
public import J2.Residue.RowPoles
public import J2.Residue.AtFace
public import J2.Path.RowSite

/-! # The pole of order four in the primitive excludes (196,294) -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {f g M : Polynomial K} {J z w v : K}

theorem orders (h : Branch P Q H z 98 2 3 84 14 7 1 14 6 5) :
    (GD.unitLeading (col H)).rootMultiplicity (z^7) = 5 ∧
      ∀ t, (GD.unitLeading (col H)).rootMultiplicity t ≤ 2 ∨
        (GD.unitLeading (col H)).rootMultiplicity t = 5 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  refine ⟨by rw [hh.order (pow_ne_zero _ h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases ht : t = 0
  · subst t
    have := (Cover.positive_zero h).2
    omega
  rw [hh.order ht,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 2
  · exact .inl hl
  have hc : ((Sieve.Edge.mk 84 14 7 1 14 6 5).corners 2 3).all
      (fun p => p.2.all fun j => decide (j ≤ 2 ∨ j = 5)) = true := by decide +kernel
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc _ (h.corners ho hz)) _ hm)

theorem early (h : Face 2 3 14 6 14 P Q f J)
    (ho : ∀ t, f.rootMultiplicity t ≤ 2 ∨ f.rootMultiplicity t = 5)
    (hr : Piece P Q T R 28 96) : X^16 ∣ slice R 27 := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [slice_coeff]
  by_contra hn
  obtain ⟨t,k,A,B,hk,_,ht,hw,hb,he⟩ := hr.pole (by decide) (by omega : i < 96) hn
  rw [h.first,order_pow h.monic.ne_zero] at ht
  rcases ho t with hl|hl
  · have hv := hw.weight hk hb (by omega : i+2*(2*14) < 96) he
      (h.source.centered t) (by omega)
    have := mul_le_mul_of_nonneg_right (show (↑(2*14:ℕ)+i-↑(3*14:ℕ):ℤ) ≤ 1 by omega)
      (Int.natCast_nonneg k)
    omega
  rw [hl] at ht
  subst k
  obtain ⟨_,_,path,_,t'⟩ := (h.chart hl (by decide)).forced (a := 8) (b := 3)
    (by decide +kernel) (by decide) rfl
  have hv : Value (center t P) (center t Q) 10 96 i (entry B i 9) := ⟨_,_,hw,hb,rfl⟩
  exact he ((hv.shifts (by decide) path).early (by decide) t'.ap t'.bp t'.first t'.second
    (by omega) (by decide))

open Sieve

theorem second (g : Routed P Q H z 2 3 84 14 84 14 7 1 14 6 5 ⟨84,7,[]⟩) : False := by
  have hs : rowSites (afterNine 294 294) 2 3 84 14 84 =
      [(⟨84,14,7,1,14,6,5⟩, ⟨84,7,[]⟩)] := by
    rw [to294]; decide +kernel
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  apply h.uniform_poles (by decide : 6*14 ≤ 84) (by decide : 21+84 < 21*6)
  intro t ht R W hp hr hd
  obtain ⟨H,z,M,B,u,v,D,c,k,path,q,he,hm⟩ :=
    h.row_site g.centered (by decide) ht (lo := 294) (hi := 294) (by decide) (by decide)
  rw [hs,List.mem_singleton,Prod.mk.injEq,Sieve.Edge.mk.injEq] at hm
  rcases hm with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨U,V,L,S,J,hf,hw,hL,hx⟩ := q.toBranch.face_piece hp (by decide)
    (e := 21) rfl (N := 96) (by decide) hr
  obtain ⟨hz,ho⟩ := orders q.toBranch
  obtain ⟨hn,hx⟩ := hx.ramified_order (by decide) hd (by decide : 16 < 96)
    (early hf ho hw) (by rw [slice_coeff]; exact nonzero hf hz ho hw hL)
  rw [← he]
  change slice R 27 ≠ 0 ∧ 21*(W*slice _ 28).rootMultiplicity 0 ≤
    21*((slice R 27).rootMultiplicity 0+1)+84
  exact ⟨hn,by norm_num at hx; omega⟩

end J2.TwoNinetyFour
