module

public import J2.CoverTilt.Orbit
public import J2.CoverTilt.Integral
public import J2.MovingSeven.Column
public import J2.Path.SideOrbits

/-! # The two consecutive integral slopes and the moving sevenfold chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem twentySixth (g : Routed P Q H z 2 3 80 20 60 16 4 1 4 3 7
    ⟨80,20,[(⟨80,20,5,1,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,W,s,ho,hl'⟩ := hp.head.orbits
  have hh : 20 = 16+1*l := s.rise
  have hl : l = 4 := by omega
  subst l
  change PositiveSide P Q L 2 3 100 80 20 60 16 5 1 4 20 4 at s
  obtain ⟨a,ha,ha'⟩ := CoverTilt.single s.col_ne ho hl'
  have h := g.toBranch
  let f := (GD.unitLeading (col H)).comp (X+C (z^4))
  obtain ⟨hz,hs⟩ := TwoTwentyEight.Twin.masses h
  have hc {U V : Plane K} {J : K} (hf : Face 2 3 4 3 16 U V f J) :
      MovingSeven.Column U V f J := by
    have he (t : K) : f.rootMultiplicity t = (GD.unitLeading (col H)).rootMultiplicity (t+z^4) := by
      unfold f
      rw [order_comp (GD.unit_monic h.col_ne).ne_zero
        (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
    exact ⟨hf,by rw [he,zero_add,hz],fun t => by rw [he]; exact hs _⟩
  obtain ⟨U,V,J,hf,α,β,hu,hv⟩ := CoverTilt.integral_rows h s (z^4) rfl rfl rfl
    (by decide) (by decide) (by decide) (N := 100) (j := 4) (i := 21) rfl rfl
    (fun h' => (hc h').nonzero)
  obtain ⟨_,hw⟩ := ha' α 2
  apply (hc hf).impossible hu.cap hv.cap (inv_ne_zero ha) (hu.center (by decide) ha _ hw)
  rw [hf.first]
  simpa only [natDegree_pow,hf.degree] using (hf.monic.pow 2).coeff_natDegree

end J2.ThreeHundred
