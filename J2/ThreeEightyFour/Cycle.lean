module

public import J2.ThreeEightyFour.Table
public import J2.CommonRow.Lower
public import J2.FourClusters.Orbit
public import J2.Path.SideOrbits
public import J2.IntegralAxis.Lower

/-! # The cubic orbit at slope 17/3 and the common index 200 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Cycle
open Polynomial Residue Poles Cluster CommonRow FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}

structure Data (P Q : Plane K) (f : K[X]) (J : K) : Prop extends
    Exterior 3 4 32 14 16 200 2 P Q f J where
  leftGrid : Grid P 1 3 96
  rightGrid : Grid Q 1 3 128
  low : Level (dir 1 2) P 48
  high : Level (dir 1 2) Q 64
  roots : ∃ a b l, Wheel f a b l

theorem input (g : Routed P Q H z 3 4 80 16 12 4 4 1 4 3 3 ⟨80,16,[(⟨80,16,17,3,16⟩,[4])]⟩) :
    ∃ U V : Plane K, ∃ f : K[X], ∃ J, Data U V f J := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,j,L,s,ho,hl⟩ := hh.head.orbits
  change PositiveSide P Q R 3 4 96 80 16 12 4 17 3 j 32 14 at s
  obtain ⟨α,β,J,ha,hb,h⟩ := s.coordinates
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 4 := ho.order_zero
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have he := hi.ramified_four (a := 5) g.toBranch s.first.bound s.second.bound ha hb h₀
    rfl rfl (by decide) rfl (by decide) h.equation h.jn
  obtain rfl : i = 200 := by omega
  have hg : Exterior 3 4 32 14 16 200 2 (MvPolynomial.C α*reindex (mixed 17 3) 96 1 P)
      (MvPolynomial.C β*reindex (mixed 17 3) 128 1 Q) (GD.unitLeading (col R)) J :=
    ⟨h,hi,rfl,by decide,⟨0,by omega,by omega⟩,by intro j h₁ h₂ h₃; omega⟩
  have hp := (Cover.level (u := 17) (v := 3) (B := 16) (D := 32) (γ := 20)
    rfl rfl g.degrees.left s.first.bound).C_mul α
  obtain ⟨U,V,h',⟨h₁,h₂⟩,hu,hv⟩ := hg.lower_rows
    (fun F G => Grid F 1 3 96 ∧ Grid G 1 3 128) (by
      intro F G i z _ hr h
      by_cases hz : z = 0
      · simpa [hz,shiftY] using h
      have hv := IntegralAxis.aligned_mod (m := 48) h.1 hr hz (by decide) (by decide)
      exact ⟨h.1.shift hv z,h.2.shift hv z⟩)
    ⟨IntegralAxis.grid_mod (p := 3) (u := 17) (E := 96) s.first.bound (by decide) α,
      IntegralAxis.grid_mod (p := 3) (u := 17) (E := 128) s.second.bound (by decide) β⟩
    (by decide) hp
  exact ⟨U,V,_,_,h',h₁,h₂,hu,hv,wheel ho hl⟩

end J2.ThreeEightyFour.Cycle
