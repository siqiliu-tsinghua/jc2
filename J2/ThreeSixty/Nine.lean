module

public import J2.ThreeFortyFour.Nine
public import J2.RationalMinors.Crossing

/-! # The ninth-order centre and an extra horizontal mass of five -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open ThreeFortyFour.Nine
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem nine (g : Routed P Q H z 3 4 75 15 70 15 5 1 5 4 9 ⟨70,5,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,J,B,L,h,t,hb,cap⟩ := RationalMinors.crossing g.toBranch g.centered rfl
    (by decide) (e := 5) rfl (N := 128) (by decide) 5 (z^5)
  let F := GD.unitLeading (col H)
  have ho (x : K) : (F.comp (X+C (z^5))).rootMultiplicity x = F.rootMultiplicity (x+z^5) := by
    rw [order_comp (GD.unit_monic g.col_ne).ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C]
  have a : Marked U V (F.comp (X+C (z^5))) J := by
    refine ⟨h,by rw [ho,zero_add,hz],?_⟩
    intro x hx
    rw [ho]
    exact hl _ (by simpa using hx)
  apply a.exclude
  intro f g u E k ht e hk
  obtain ⟨l,hl,hm⟩ := a.moments ht e hk t hb
  apply Singular.congr _ hl
  apply of_dets
  · apply vanish_of e.unit hm (by decide) (i := 26) (by simp [Fin.sum_univ_succ])
    exact cap (h := 4) (n := 74) (by decide) (by decide) (by decide) (by decide) (by decide)
  · apply vanish_of e.unit hm (by decide) (i := 35) (by simp [Fin.sum_univ_succ])
    exact cap (h := 5) (n := 115) (by decide) (by decide) (by decide) (by decide) (by decide)
  apply vanish_of e.unit hm (by decide) (i := 45) (by simp [Fin.sum_univ_succ])
  exact cap (h := 6) (n := 165) (by decide) (by decide) (by decide) (by decide) (by decide)

end J2.ThreeSixty
