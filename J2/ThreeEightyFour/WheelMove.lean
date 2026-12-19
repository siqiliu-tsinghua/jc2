module

public import J2.ThreeEightyFour.WheelLink
public import J2.ThreeEightyFour.WheelMoment
public import J2.ThreeEightyFour.WheelApprox
import J2.FivePair.Move
import J2.Local.Improve
import J2.Residue.ReadZoom

/-! # The correction and the translation of the outer triple -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

structure Moved (P Q : Plane K) (J z a : K) : Prop where
  nz : J ≠ 0
  an : a ≠ 0
  link : z*entry P 1 9 = 12*a*entry P 0 9
  p : Bound (inward 7 4) P (-63)
  q : Bound (inward 7 4) Q (-84)
  pTop : entry P 0 9 ≠ 0
  qTop : entry Q 0 12 ≠ 0
  spec : x K^12 ∣ Q^3-P^4
  jac : localJac 18 24 P Q = MvPolynomial.C J*x K^35
  hv : Value P ((y K+MvPolynomial.C z+MvPolynomial.C a*x K)*Q) 9 512 8 0

omit [CharZero K] [IsAlgClosed K] in
private theorem subtract_multiple {m N : ℕ} (h : Value P Q m N i v) (T : Plane K) :
    Value P (Q-T*P) m N i v := by
  obtain ⟨B,R,h,hb,hr⟩ := h
  obtain ⟨V,H,Z,W,hc,hp,hq⟩ := h.data
  exact ⟨B,R,⟨h.monic,h.low,V,H-T*V,Z,W-T*Z,hc,hp,by rw [hp,hq]; ring⟩,hb,hr⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem fixed (z a : K) (P : Plane K) (j : ℕ) :
    entry (move z a P) 0 j = entry (center z P) 0 j := by
  rw [← coeffX_coeff,← coeffX_coeff,coeffX_zero,coeffX_zero]
  exact congrArg (fun f : K[X] => f.coeff j) (FivePair.move_border a _)

omit [CharZero K] [IsAlgClosed K] in
private theorem moved_jac (h : localJac 18 24 P Q = MvPolynomial.C J*x K^35) (z a b : K) :
    localJac 18 24 (move z a P) (move z a (corrected b P Q)) =
      MvPolynomial.C J*x K^35 := by
  have h₁ := localJac_cancel (E := 18) (F := 24) (T := 24) (s := 1) (r := 1)
    (by decide) (by decide) b P Q
  norm_num [h] at h₁
  unfold move center
  rw [localJac_subst_y,localJac_subst_y,corrected,h₁]
  simp [shiftY,x,y]

theorem Stage.moved (h : Stage P Q f L J) :
    ∃ U V z a, Moved U V J z a := by
  obtain ⟨z,hz,h₃,hf,_⟩ := h.factor
  obtain ⟨a,t⟩ := h.outer h₃
  obtain ⟨ha,hlink⟩ := h.link hz hf t
  obtain ⟨b,W,hw⟩ := h.correct
  have hc := h.toFace.chart h₃ (by decide)
  have hp : Bound (inward 7 4) (move z a P) (-63) := t.first
  have he : move z a (corrected b P Q) =
      move z a Q-MvPolynomial.C b*(x K^6*move z a P) := by simp [move,center,corrected]
  refine ⟨move z a P,move z a (corrected b P Q),z,a,h.jn,ha,hlink,hp,?_,?_,?_,
    ⟨move z a W,?_⟩,moved_jac h.equation z a b,?_⟩
  · rw [he]
    exact t.second.sub ((((bound_x K _).pow 6).mul hp).C_mul b |>.mono (by
      rw [inward_zero]; norm_num))
  · rw [fixed]
    exact MvPolynomial.mem_support_iff.mp hc.first.mem
  · rw [fixed,← coeffX_coeff,coeffX_zero,corrected]
    have hh : entry (center z Q) 0 12 ≠ 0 := MvPolynomial.mem_support_iff.mp hc.second.mem
    rw [← coeffX_coeff,coeffX_zero] at hh
    simpa [center] using hh
  · have hx := congrArg (move z a) hw
    simpa [move,center] using hx
  · have ht := (h.recover hz h₃).shift (by decide) (by decide : 0 < 1) a
    let D := y K+MvPolynomial.C z+MvPolynomial.C a*x K
    have hv : Value (move z a P) (D*move z a Q) 9 512 8 0 := by
      simpa [D,move,center,shiftY,add_right_comm] using ht
    rw [he,show D * (move z a Q-MvPolynomial.C b*(x K^6*move z a P)) =
      D*move z a Q-(D*MvPolynomial.C b*x K^6)*move z a P by ring]
    exact subtract_multiple hv _

end J2.ThreeEightyFour.Wheel
