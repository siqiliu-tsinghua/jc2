module

public import J2.FourHundred.Table
public import J2.CommonRow.InnerMoment
import J2.Thirteen.Angle
import J2.Path.SideOrders

/-! # A ninth coefficient for the thirteenfold contact on the second face -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track14 (g : Routed P Q H z 2 5 60 20 40 16 3 1 8 2 13 ⟨60,20,[(⟨60,20,5,1,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,t⟩ := legs.head.realize
  have hr : 20 = 16+1*l := t.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q T 2 5 80 60 20 40 16 5 1 4 40 4 at t
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 2) (q := 0) (i := 270)
    g.toBranch t (by
      exact ⟨z^3,by rw [g.toBranch.col_order]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  obtain ⟨F,κ,hF,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners hF hz
  rw [show (Sieve.Edge.mk 40 16 3 1 8 2 13).corners 2 5 = [(1,[13])] by
    decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
  have h₀ := (g.toBranch.column_positions hF).order_zero
  rw [← Opposite.masses_total,hc.2] at h₀
  have hr : (GD.unitLeading (col H)).rootMultiplicity (z^3) = 13 := by
    rw [GD.unit_order g.col_ne,g.toBranch.col_order]
  apply Thirteen.exclude_face h (pow_ne_zero 3 g.root_ne) hr h₀
  have ho (x : K) (hx : x ≠ 0) : (GD.unitLeading (col T)).rootMultiplicity x ≤ 4 := by
    rw [GD.unit_order t.col_ne]
    exact t.col_order_le hx
  have hv := ht.rational (p := 2) (q := 1) (j := 0) (i := 9) (N := 600) (M := 256)
    (k := 43) (by decide) ho (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  simp only [pow_zero,pow_one,one_mul V] at hv
  have hm : (border (U^2)).Monic := by rw [map_pow,h.first]; exact (h.monic.pow _).pow _
  have hd : (border (U^2)).natDegree = 64 := by rw [map_pow,h.first,natDegree_pow,natDegree_pow,h.degree]
  obtain ⟨B,R,hw,hb,he⟩ := hv.unramify ht.vp (by decide) (by decide) hm hd
  have hs (b : K) : (border B).rootMultiplicity b =
      2*(2*(GD.unitLeading (col H)).rootMultiplicity b) := by
    rw [hb,map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
  have hh := hw.select_rational (z := z^3) (k := 52) (by rw [hs,hr])
    (by decide) (by decide) (i := 9) (by decide) (h.source.single.denominator (by decide)) (by
      intro b hb _
      have he := Cover.two_orders h.monic.ne_zero hb
      rw [h.degree,hr] at he
      rw [hs]
      constructor <;> omega)
  rwa [map_pow,he] at hh

end J2.FourHundred
