module

public import J2.FourHundred.Table
public import J2.FourHundred.FourDelay
public import J2.Residue.SideSeries
public import J2.Path.SideOrbits
public import J2.TwoTwentyFour.Eighth
public import J2.UnitGap.Input

/-! # Transport through the fourth-order orbits of the slope nine over two -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track15 (g : Routed P Q H z 3 4 80 20 44 12 4 1 4 3 3 ⟨80,20,[(⟨80,20,9,2,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨L,l,W,s,ho,hl⟩ := legs.head.orbits
  have hr : 20 = 12+2*l := s.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q L 3 4 100 80 20 44 12 9 2 4 20 7 at s
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have he := side_series_custom g.toBranch s h (h.only_center g.centered (by decide))
    (a := 4) (by decide) (.inl (by decide)) (d := 1) (by decide) rfl rfl (e := 29) rfl
    (i := 23) (by decide) (j := 5) rfl (N := 40) (by decide) (by decide) (by decide)
    (n := 192) (by decide)
  have hv := he (by
    intro α β hα hβ q hq U V _ x hx hx' v hw
    have he := ho.order hx
    rw [GD.unit_order s.col_ne] at he
    have hm : (col L).rootMultiplicity x ∈ Opposite.masses W :=
      (Opposite.masses_mem _).mpr ⟨_,(GD.root_mem ho.ne).mpr (he ▸ hx'),he.symm⟩
    have ht : (col L).rootMultiplicity x = 4 := by simpa [hl] using hm
    have hc := UnitGap.scale (s.chart (b := 1) s.col_ne ht (by decide)) hα hβ
    rw [ht] at hw
    apply four_delay _ hq hw
    unfold U V
    rw [map_mul,map_mul,show center x (MvPolynomial.C α) = MvPolynomial.C α by simp [center],
      show center x (MvPolynomial.C β) = MvPolynomial.C β by simp [center]]
    exact hc)
  obtain ⟨_,_,_,_,_,hf,hp,hb,hz⟩ := hv
  exact TwoTwentyFour.eighth_local g.toBranch hf hp hb hz

end J2.FourHundred
