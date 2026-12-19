module

public import J2.ThreeEightyFour.WheelMove
import J2.ThreeEightyFour.TwelveSlide

/-! # Center the quadratic shift without changing the linear coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

structure Placed (P Q : Plane K) (J z a w : K) : Prop where
  nz : J ≠ 0
  an : a ≠ 0
  link : z*entry P 1 9 = 12*a*entry P 0 9
  p : Bound (inward 7 4) P (-63)
  q : Bound (inward 7 4) Q (-84)
  pTop : entry P 0 9 ≠ 0
  qTop : entry Q 0 12 ≠ 0
  spec : x K^12 ∣ Q^3-P^4
  jac : localJac 18 24 P Q = MvPolynomial.C J*x K^35
  centered : entry P 2 8 = 0
  hv : Value P ((shiftY 2 w+MvPolynomial.C z+MvPolynomial.C a*x K)*Q) 9 512 8 0

omit [CharZero K] [IsAlgClosed K] in
private theorem static_entry (P : Plane K) (w : K) (hi : i < 2) (j : ℕ) :
    entry (subst (x K) (shiftY 2 w) P) i j = entry P i j := by
  obtain ⟨W,hw,_⟩ := Twelve.slide P (by decide : 0 < 2) w
  rw [← coeffX_coeff,← coeffX_coeff,coeffX_eq (m := 2) (Q := P) ⟨W,by rw [hw]; ring⟩ hi]

omit [IsAlgClosed K] in
theorem Moved.place (h : Moved P Q J z a) : ∃ U V w, Placed U V J z a w := by
  let w := -entry P 2 8 / (9*entry P 0 9)
  have hw := bound_shiftY (w := inward 7 4) (n := 2)
    (by rw [inward_zero,inward_one]; norm_num) w
  let t := subst (x K) (shiftY 2 w)
  refine ⟨t P,t Q,w,h.nz,h.an,?_,h.p.subst (bound_x _ _) hw,h.q.subst (bound_x _ _) hw,
    ?_,?_,?_,?_,?_,?_⟩
  · unfold t
    rw [static_entry P w (by decide : 1 < 2),static_entry P w (by decide : 0 < 2)]
    exact h.link
  · unfold t
    rw [static_entry P w (by decide : 0 < 2)]
    exact h.pTop
  · unfold t
    rw [static_entry Q w (by decide : 0 < 2)]
    exact h.qTop
  · obtain ⟨W,he⟩ := h.spec
    exact ⟨t W,by simpa [t] using congrArg t he⟩
  · unfold t
    rw [localJac_subst_y,h.jac]
    simp [shiftY,x,y]
  · unfold t
    rw [← coeffX_coeff,Twelve.slide_row _ (by decide : 0 < 2),coeff_add,coeff_C_mul,
      coeff_derivative,coeffX_coeff,← coeffX_zero,coeffX_coeff]
    have hn := h.pTop
    dsimp [w]
    norm_num
    field_simp
    ring
  · simpa [t] using h.hv.shift (by decide) (by decide : 0 < 2) w

end J2.ThreeEightyFour.Wheel
