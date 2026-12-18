module

public import J2.RationalMinors.Single
public import J2.RationalMinors.PowerCrossing
public import J2.Path.Apply
public import J2.Path.SingleOrbit
public import J2.Residue.Select
public import J2.Twelve.End

/-! # Testing the twelfth order column in both directions -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open RationalMinors
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem twelveTwenty (g : Routed P Q H z 2 3 100 20 80 20 5 1 20 4 12 ⟨80,5,[]⟩) : False := by
  obtain ⟨U,V,J,A,D,h,hj,hu,hv⟩ := profiles_of_le g.toBranch g.centered rfl (by decide)
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 5) (by decide) (by decide +kernel)
  apply Twelve.column (h.chart hz (by decide))
  · obtain ⟨B,W,hw,hb,he⟩ := hu.single hv (linear hj) (e := 25) rfl (N := 512) (by decide)
    rw [← he 22 (by decide) (by decide)]
    apply hw.select (by rw [hb,h.first,order_pow h.monic.ne_zero,hz]) (by decide)
      (by decide) _ h.source
    · intro t ht _
      have := hl t ht
      rw [hb,h.first,order_pow h.monic.ne_zero]
      constructor <;> omega
    decide
  obtain ⟨B,W,hw,hb,he⟩ := hv.single (hu.pow (by decide : 0 < 7))
    ⟨D,A,1,7,hj.swap,by decide,(pow_one _).symm,rfl⟩ (e := 225) rfl (N := 512) (by decide)
  rw [← he 222 (by decide) (by decide),← map_pow]
  apply hw.select_power (by rw [hb,h.second,order_pow h.monic.ne_zero,hz]) (by decide)
    (by decide) _ (h.source.swap.power 7)
  · intro t ht _
    have := hl t ht
    rw [hb,h.second,order_pow h.monic.ne_zero]
    constructor <;> omega
  decide

end J2.ThreeSixty
