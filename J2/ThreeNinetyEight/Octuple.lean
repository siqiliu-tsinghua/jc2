module

public import J2.ThreeNinetyEight.Table
public import J2.Octuple363.End
public import J2.RationalMinors.PowerCrossing

/-! # An octuple root with three more units of horizontal mass -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track6 (g : Routed P Q H z 7 11 27 9 24 9 3 1 3 2 8 ⟨24,3,[]⟩) : False := by
  obtain ⟨U,V,J,R,S,h,hj,hp,hq⟩ := RationalMinors.profiles g.toBranch g.centered rfl (by decide)
  obtain ⟨b,hb,ho,_⟩ := Cover.orbit g.toBranch
  have hz : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by
    have := Cover.positive_zero g.toBranch
    omega
  rw [two_roots h.monic hb h.degree hz (ho b rfl),pow_one] at h
  have hs := h.translate b
  rw [mul_comp,X_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right] at hs
  have hm : J2.mixed (↑(3:ℕ)) (↑(1:ℕ)) = dir (-1) 3 := by funext i; fin_cases i <;> simp
  have hu : Bound (inward 3 1) U (-21) := by
    have ht := Cover.original_bound (u := 3) (v := 1) (E := 21) (P := R)
      (by rw [hm]; exact hp.side) (1:K)
    rw [map_one,one_mul,hm] at ht
    rw [hp.coord]
    exact ht
  have hv : Bound (inward 3 1) V (-33) := by
    have ht := Cover.original_bound (u := 3) (v := 1) (E := 33) (P := S)
      (by rw [hm]; exact hq.side) (1:K)
    rw [map_one,one_mul,hm] at ht
    rw [hq.coord]
    exact ht
  have he : Octuple363.Board (center b U) (center b V) b J :=
    ⟨hs,hb,Or.inr ⟨R,S,U,hp,hj,hq.side,rfl,congrArg (center b) hq.coord⟩,
      by rw [Octuple363.center_cancel]; exact hu,
      by rw [Octuple363.center_cancel]; exact hv⟩
  exact he.exclude

end J2.ThreeNinetyEight
