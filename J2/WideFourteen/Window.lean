module

public import J2.FourteenPlace.Window
public import J2.Moment.Tilt
public import J2.Moment.Prepare

/-! # The tilted quotient and its two exterior residues -/

@[expose] public section
noncomputable section
namespace J2.WideFourteen
open Polynomial Residue Poles
open scoped Classical

open Fourteen Moment
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V A B R W H T G L Z : Plane K} {z b v J : K} {f F : K[X]} {i j m n k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem top (t : Fourteen.Marked P Q f J) :
    (border P).coeff 60 = 1 ∧ (border Q).coeff 75 = 1 := by
  rw [t.first,t.second,← show (f^4).natDegree = 60 by rw [natDegree_pow,t.degree],
    ← show (f^5).natDegree = 75 by rw [natDegree_pow,t.degree]]
  exact ⟨(t.monic.pow _).coeff_natDegree,(t.monic.pow _).coeff_natDegree⟩

theorem quotient (t : Fourteen.Marked P Q f J)
    (hp : Trapezoid P 1 12 60) (hq : Trapezoid Q 1 15 75) :
    ∃ Z, Trapezoid Z 1 5 26 ∧ FourteenPlace.Window P Q Z 31 := by
  obtain ⟨U,u,U',m⟩ := preparation (show (border P).Monic by rw [t.first]; exact t.monic.pow _)
    (show (border P).natDegree = 60 by rw [t.first,natDegree_pow,t.degree]) (by decide)
    (by decide : 0 < 300)
  have hT := t.end_form.1
  have hP : (border P).rootMultiplicity 0 = 56 := by
    rw [t.first,order_pow t.monic.ne_zero,t.root]
  have h₂ : Bound (inward 1 5) (y K^11*Q) (-81) :=
    (((bound_y _ _).pow _).mul hT.second).mono (by decide)
  have hb : Moment.Quiet U (u*(y K^11*Q)) 60 6 := by
    apply m.quiet (r := 81) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 5)
      hT.first h₂ (t.source.multiple _)
    · intro i hi z hz hl
      have h₁ := other_order t.monic.ne_zero t.root hz
      rw [t.degree] at h₁
      rw [t.first,order_pow t.monic.ne_zero] at hl ⊢
      rw [show f.rootMultiplicity z = 1 by omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨Z,hZx,hZ⟩ := m.clear (by decide) (by decide) hb
  have hz := Moment.bound hT.first h₂ (k := 56) (by rw [wt_inward,idx_left,idx_right]; decide)
    (OneSixtyFive.Seven.first_coeff hP (by rw [t.first]; exact pow_ne_zero _ t.monic.ne_zero)) hZx hZ
  have hy : Bound (dir (-1) 1) (y K^11) 11 := ((bound_y _ _).pow _).mono (by decide)
  have ht : Trapezoid Z 1 5 26 := ⟨hZx,Moment.bound hp.right (hy.mul hq.right)
    (k := 60) (by rw [wt_dir,idx_left,idx_right]; decide) ((top t).1.trans_ne one_ne_zero) hZx hZ⟩
  exact ⟨Z,ht,ht.box,hz,hZ⟩

end J2.WideFourteen
