module

public import J2.MovingSeven.Cubic
public import J2.Trace.Mean
public import J2.FourSplit.Reverse

/-! # The reciprocal center with a simple pole and the cubic mean constraint -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] {P Q Z : Plane K} {J z : K}
  {p f M D E N W : Polynomial K}

structure Upper (P Q : Plane K) (f : Polynomial K) (J z : K) : Prop extends
    Sevens P Q f J where
  capP : Trapezoid P 1 8 32
  capQ : Trapezoid Q 1 12 48
  nz : z ≠ 0
  base : border (center z (Moment.tilt 1 8 32 P)) = X^8

theorem arc [CharZero K] [IsAlgClosed K] (hn : J ≠ 0) (hz : z ≠ 0)
    (hU : border (center z (Moment.tilt 1 8 32 P)) = X^8)
    (he : localJac 40 60 (Moment.tilt 1 8 32 P) (Moment.tilt 1 12 48 Q) =
      MvPolynomial.C (-J)*x K^96*y K^2) :
    ∃ p : Polynomial K, p.eval 0 = z ∧
      Light.Deep 5 40 (translateY p (Moment.tilt 1 8 32 P)) ∧
      Light.Deep 5 60 (translateY p (Moment.tilt 1 12 48 Q)) := by
  have hu : localJac (↑(40:ℕ)) (↑(60:ℕ)) (Moment.tilt 1 8 32 P) (Moment.tilt 1 12 48 Q) =
      x K^(40+60-4:ℕ)*(MvPolynomial.C (-J)*y K^2) := by
    rw [show (↑(40:ℕ):ℤ) = 40 from rfl,show (↑(60:ℕ):ℤ) = 60 from rfl,he]
    change _ = x K^96*_
    ring
  exact Light.unit_arc (FourSplit.starts hU) (by decide) (by decide : 40 = 5*8)
    (by decide : 4 < 5) hu (by simp [hn,hz]) (by decide +kernel)

namespace Upper
variable (h : Upper P Q f J z)
include h

theorem top_coeff : (border P).coeff 32 = 1 := by rw [← slice_border,h.top]

variable [CharZero K]

theorem equation_tilt :
    localJac 40 60 (Moment.tilt 1 8 32 P) (Moment.tilt 1 12 48 Q) =
      MvPolynomial.C (-J)*x K^96*y K^2 :=
  h.capP.tilt_eqn h.capQ h.equation (j := 2) (by decide)

theorem width [IsAlgClosed K] :
    ∃ p : Polynomial K, p.eval 0 = z ∧
      Light.Deep 5 40 (translateY p (Moment.tilt 1 8 32 P)) ∧
      Light.Deep 5 60 (translateY p (Moment.tilt 1 12 48 Q)) :=
  arc h.jn h.nz h.base h.equation_tilt

theorem resonance (hw : Light.Deep 5 40 (translateY p (Moment.tilt 1 8 32 P))) :
    (p^3).coeff 4 = 0 := by
  apply Trace.mean_resonance (n := 96) (J := -J/3) (j := 3) (a := 5)
    _ (tilt_width P 1 8 32) (tilt_width Q 1 12 48) (tilt_height 1 8 32 P)
    (h.capP.top h.top_coeff) hw (by decide) (by decide)
    (div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num)) rfl (by decide)
  change localJac 40 60 _ _ = _
  rw [h.equation_tilt]
  have hj : MvPolynomial.C (σ := Fin 2) (-J/3) * 3 = -MvPolynomial.C J := by
    rw [← map_neg,← map_ofNat MvPolynomial.C (n := 3),← map_mul,div_mul_cancel₀ _ (by norm_num)]
  simp [x,y]
  linear_combination -(x K)^96*(y K)^2*hj

end Upper

theorem variance (r : Rows P M D E) (hm : Mother f M) (hf : border P = f^2)
    (hp : Trapezoid P 1 8 32) (hw : Light.Deep 5 40 (translateY p (Moment.tilt 1 8 32 P))) :
    (16*E-7*D^2).natDegree ≤ 4 := by
  have hv := hp.variance (a := 5) (by decide) hw
  rw [hf,hm.factor,r.first,r.second] at hv
  have he : (16:Polynomial K)*(span K^7*M)^2*(span K^10*E)-
      7*(span K^12*M*D)^2 = span K^24*M^2*(16*E-7*D^2) := by ring
  norm_num only [Nat.cast_ofNat] at hv
  rw [he] at hv
  by_cases hz : 16*E-7*D^2 = 0
  · simp [hz]
  have h₀ := pow_ne_zero 24 (show span K ≠ 0 from span_monic.ne_zero)
  have h₁ := pow_ne_zero 2 hm.monic.ne_zero
  rw [natDegree_mul (mul_ne_zero h₀ h₁) hz,natDegree_mul h₀ h₁,natDegree_pow,
    natDegree_pow,span_degree,hm.degree] at hv
  omega

theorem den_cap (K : Type*) [Field K] :
    Trapezoid (den K) 1 0 14 := by
  refine ⟨den_box.left,?_⟩
  intro w hw
  have h := den_box.right w hw
  rw [wt_axis] at h
  rw [wt_dir]
  omega

theorem Upper.fifth (h : Upper P Q f J z) (t : Cleared P Q Z)
    (hn : coeffX Z 5 = span K^4*N) (hz : p.eval 0 = z)
    (hw : Light.Deep 5 40 (translateY p (Moment.tilt 1 8 32 P)))
    (hv : Light.Deep 5 60 (translateY p (Moment.tilt 1 12 48 Q))) :
    N.natDegree ≤ 2 := by
  have hZ : Trapezoid Z 1 7 30 :=
    ⟨t.xbound,Moment.bound (N := 8) h.capP.right ((den_cap K).right.mul h.capQ.right)
      (by rw [wt_dir,idx_left,idx_right]; decide) (h.top_coeff.trans_ne one_ne_zero) t.xbound
      t.relation⟩
  have ht := (FourSplit.three h.capP ((den_cap K).mul h.capQ) hZ (by decide)
    rfl (k := 0) rfl (by rw [pow_zero,one_mul]; exact t.relation)).1
  rw [(den_cap K).tilt_mul h.capQ] at ht
  have hd := ht.shift (by decide) (-p)
  rw [show move (-p) = translateY p by simp [move,moveY,translateY],map_mul] at hd
  have ha : border (translateY p (Moment.tilt 1 8 32 P)) = X^8 := by
    rw [translateY,border_subst,map_add,border_along,hz]
    simpa [center,border_subst] using h.base
  have hb := hd.divides (by decide) ha (by decide : 0 < 5) hw (r := 60)
    (((nonpos _ 5 1).mul hv).mono (by decide)) (by decide : 25+5*(8-1) ≤ 60)
  have he := hZ.drop (i := 5) (by decide) hb
  by_cases hu : N = 0
  · simp [hu]
  rw [hn,natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hu,natDegree_pow,span_degree] at he
  omega

theorem Upper.criteria [CharZero K] [IsAlgClosed K] (h : Upper P Q f J z) :
    Criteria true P Q f := by
  intro M D E N Z hm r t hn
  obtain ⟨p,hz,hw,hv⟩ := h.width
  have hd := r.first_bound hm (k := 7) (h.capP.degree 1)
  exact ⟨hd,r.second_bound (k := 14) (h.capP.degree 2),h.fifth t hn hz hw hv,
    variance r hm h.first h.capP hw,read_cube h.capP r hm h.first hd hw (h.resonance hw)⟩

end J2.MovingSeven
