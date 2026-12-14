module

public import J2.TwoTwentyFive.Eleven
public import J2.Residue.SingleSeries
public import J2.Cover.Masses

/-! # The elevenfold point and strict horizontal decay at slope thirteen fourths -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue

open Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem second (g : Routed P Q H z 2 3 65 20 65 20 4 1 15 3 11 ⟨65,5,[]⟩) : False := by
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,L,W,J,h,hw,hl,he⟩ := single_series g.toBranch hT
    (hT.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 19) rfl (w := 4) (by decide) (.inr ⟨by decide,by decide⟩)
  obtain ⟨F,κ,hp,hz⟩ := g.toBranch.positions
  have ho := g.toBranch.column_positions hp
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity (z^4) = 11 := by
    rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz]
  apply (TwoTwentyFive.eleven h hw hl (by decide) h₀ ?_).2 (he 16 (by decide) (by decide))
  have hx := g.toBranch.corners hp hz
  have hc : ∀ v ∈ (Sieve.Edge.mk 65 20 4 1 15 3 11).corners 2 3,
      v.2.sum = 16 ∧ ∀ i ∈ v.2, i ≤ 4 ∨ i = 11 := by decide +kernel
  obtain ⟨hn,hs⟩ := hc _ hx
  have hd : F.natDegree = 16 := (masses_total F).symm.trans hn
  intro t ht
  by_cases ht' : t = 0
  · rw [hd] at ho
    rw [ht',ho.order_zero]
  rw [ho.order ht',pow_one]
  by_cases hm : F.rootMultiplicity t = 0
  · omega
  have hk := hs _ ((masses_mem F).mpr ⟨t,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  have := Cover.two_orders ho.ne ht
  omega

end J2.TwoFiftyFive
