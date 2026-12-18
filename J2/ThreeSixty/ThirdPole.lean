module

public import J2.Path.SideThird
public import J2.SeventeenLink.Move

/-! # The pole of order three across a ramified intermediate side -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {L U V W B : Plane K} {A : K[X]} {i v : ℕ}

namespace ThirdSide

private theorem start (h : Branch P Q H z 120 2 3 57 21 3 1 6 2 17)
    (hf : Face 2 3 6 2 21 U V (GD.unitLeading (col H)) J)
    (hw : Piece U V B W 42 100) (hi : i ≤ 6) : entry W i 41 = 0 ↔ i < 6 := by
  have hb := hw.border_of_degree (by decide) (hf.monic.pow 2)
    (by rw [natDegree_pow,hf.degree]) one_ne_zero (by rw [map_one,one_mul,hf.first])
  have ht := TwoFiftyTwo.seventeen_mark h (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) hf
  rw [← shift_entry hw.low (by decide) (z^3)]
  exact ht.initial (hw.shift _) (by rw [border_center,border_center,hb,hf.first]) hi

theorem pole (h : Branch P Q H z 120 2 3 57 21 3 1 6 2 17)
    (s : PositiveSide P Q L 2 3 120 90 30 57 21 11 3 3 60 8)
    (hp : Top (axis 1) P 60) (hr : Fraction P Q 60 A R) (hn : A*slice P 60 ≠ 0) :
    slice R 59 ≠ 0 ∧ (A*slice P 60).rootMultiplicity 0 ≤ (slice R 59).rootMultiplicity 0+3 := by
  change Top (axis 1) P ↑(2*30:ℕ) at hp
  change Fraction P Q (2*30) A R at hr
  change A*slice P (2*30) ≠ 0 at hn
  refine PositiveSide.sharp_order (r := 2) (w := 3) (E := 6) (C' := 2) (k := 17)
    (u := 11) (v := 3) (D := 60) (c := 8) (B := 21) (b := 30) (m := 90) (M := 57) (l := 3)
    (R := R) (A := A) h s (d := 2) (by decide) rfl rfl (l' := 3)
    (SideVanish.light (by decide)) (by decide) (by decide) (by decide) (q := 100) (by decide)
    ?_ ?_ hp hr hn (fun _ => s.col_order_le)
  · intro U V J hf T W hw j hj
    exact (start h hf hw hj.le).mpr hj
  intro U V J w hf hv ht
  obtain ⟨B,W,hw,_,he⟩ := ht.unramify (i := 6) (N := 100) (m := 42) hv (by decide) (by decide)
    (by rw [hf.first]; exact hf.monic.pow _)
    (by rw [hf.first,natDegree_pow,hf.degree])
  rw [← he]
  exact mt (start h hf hw le_rfl).mp (lt_irrefl _)

omit [CharZero K] [IsAlgClosed K] in
theorem cap (h : Bound (axis 0) P i) : Bound (axis 0) (ramify 3 P) ↑(3*i:ℕ) := by
  have h' : Bound (dir 3 0) P ↑(3*i:ℕ) := by
    intro j hj
    have := h j hj
    rw [wt_axis] at this
    rw [wt_dir]
    omega
  rw [ramify,zoom,pow_zero,one_mul]
  exact h'.subst ((bound_x _ _).pow 3) (bound_y _ _)

omit [CharZero K] [IsAlgClosed K] in
theorem shift (z : K) (p : K[X]) :
    center z (translateY (expand K v p) (ramify v P)) =
      ramify v (center z (translateY p P)) := by
  have hc (R : Plane K) (G : K[X]) :
      center z (translateY G R) = subst (x K) (y K+MvPolynomial.C z+along G) R := by
    simp only [center,translateY,subst_subst,subst_x,subst_y,map_add,subst_along]
  rw [hc,hc,← ramify_along]
  simp only [ramify,zoom,pow_zero,one_mul,subst_subst,map_pow,subst_x,subst_y,subst_C,map_add]

end ThirdSide

end J2.ThreeSixty
