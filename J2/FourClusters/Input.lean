module

public import J2.FourClusters.Lower
public import J2.Path.SideOrbits
public import J2.IntegralAxis.Chart

/-! # The polynomial chart of the last degree 320 route -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b l : K}
    {f g L : K[X]} {D c m n i j k N : ℕ}


/-- The same normalized pair is used for each of the four terminal expansions. -/
structure Data (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Stage P Q f J where
  roots : ∃ a b l : K, Wheel f a b l
  low : Level (dir 1 1) P 48
  high : Level (dir 1 1) Q 64

omit [IsAlgClosed K] in
theorem Data.jacobian (h : Data P Q f J) :
    jac (IntegralAxis.chart 3 48 P) (IntegralAxis.chart 3 64 Q) =
      MvPolynomial.C (J/3)*x K^2 :=
  IntegralAxis.chart_source (by decide) (E := 48) (D := 64) h.low h.high h.leftGrid h.rightGrid
    (n := 102) h.equation rfl

theorem reduce (g : Routed P Q H z 3 4 64 16 12 4 4 1 4 3 3
    ⟨64,8,[(⟨64,16,13,3,8⟩,[4])]⟩) :
    ∃ (U V : Plane K) (f : K[X]) (J : K), Data U V f J := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,j,L,s,ho,hl⟩ := hh.head.orbits
  change PositiveSide P Q R 3 4 80 64 16 12 4 13 3 j 16 10 at s
  obtain ⟨α,β,J,ha,hb,h⟩ := s.coordinates
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 4 := ho.order_zero
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [h₀]; decide) (by rw [h₀]; decide)
  have he := hi.ramified_four (a := 1) g.toBranch s.first.bound s.second.bound ha hb h₀
    rfl rfl (by decide) rfl (by decide) h.equation h.jn
  obtain rfl : i = 100 := by omega
  have hg : Stage (MvPolynomial.C α*reindex (mixed 13 3) 48 1 P)
      (MvPolynomial.C β*reindex (mixed 13 3) 64 1 Q) (GD.unitLeading (col R)) J :=
    ⟨⟨h,hi,h₀⟩,IntegralAxis.grid (p := 3) (u := 13) (E := 48) s.first.bound (by decide) α,
      IntegralAxis.grid (p := 3) (u := 13) (E := 64) s.second.bound (by decide) β⟩
  obtain ⟨a,b,l,r⟩ := wheel ho hl
  obtain ⟨U,V,t,hp,hq⟩ := hg.lower r
    ((Cover.level (u := 13) (v := 3) (B := 16) (D := 16) (γ := 16)
      rfl rfl g.degrees.left s.first.bound).C_mul α)
    ((Cover.level (u := 13) (v := 3) (B := 16) (D := 16) (γ := 16)
      rfl rfl g.degrees.right s.second.bound).C_mul β)
  exact ⟨U,V,_,_,t,⟨a,b,l,r⟩,hp,hq⟩

end J2.FourClusters
