module

public import J2.CoverTilt.Integral
public import J2.CoverTilt.Orbit
public import J2.Path.SideOrbits
public import J2.WideFourteen.Window

/-! # The fourteenfold column between the two consecutive integral slopes -/

@[expose] public section
noncomputable section
namespace J2.WideFourteen
open Polynomial Residue Poles
open scoped Classical

open Fourteen Moment
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V A B R W H T G L Z : Plane K} {z b v J : K} {f F : K[X]} {i j m n k : ℕ}

theorem input (g : Routed P Q H z 4 5 54 18 42 15 3 1 3 2 14 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) :
    ∃ U V : Plane K, ∃ f J b, Fourteen.Marked U V f J ∧ Trapezoid U 1 12 60 ∧ Trapezoid V 1 15 75 ∧
      b ≠ 0 ∧ border (center b (Moment.tilt 1 12 60 U)) = X^12 := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,W,s,ho,hl⟩ := hs.head.orbits
  have hh : 18 = 15+1*l := s.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q L 4 5 72 54 18 42 15 4 1 3 18 3 at s
  obtain ⟨a,ha,ha'⟩ := CoverTilt.single s.col_ne ho hl
  have h := g.toBranch
  let f := (GD.unitLeading (col H)).comp (X+C (z^3))
  have hc {U V : Plane K} {J : K} (hf : Face 4 5 3 2 15 U V f J) :
      Fourteen.Marked U V f J := by
    refine ⟨hf,?_⟩
    unfold f
    rw [order_comp (GD.unit_monic h.col_ne).ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,GD.unit_order h.col_ne,h.col_order]
  obtain ⟨U,V,J,hf,α,β,hu,hv⟩ := CoverTilt.integral_rows h s (z^3) rfl rfl rfl
    (by decide) (by decide) (by decide) (N := 128) (j := 3) (i := 19) rfl rfl (by
      intro U V J ht hw
      obtain ⟨B,R,hR,he⟩ := hw
      have hb : border B = border U :=
        hR.border_of_degree (by decide) (by rw [ht.first]; exact ht.monic.pow _)
          (by rw [ht.first,natDegree_pow,ht.degree]) (one_ne_zero (α := K)) (by simp)
      exact (hc ht).signal (Fourteen.third K) hR hb he)
  obtain ⟨_,hw⟩ := ha' α 4
  exact ⟨U,V,f,J,_,hc hf,hu.cap,hv.cap,inv_ne_zero ha,hu.center (by decide) ha
    (top (hc hf)).1 hw⟩

end J2.WideFourteen
