module

public import J2.ThreeEightyFour.AtlasSlope

/-! # The marked origin and linear changes of variable -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t : K}

/-- Coefficients at the marked origin before any division by its value. -/
theorem Ladder.values (h : Ladder q U V H e Z w c g R d t)
    (a : Blocks q A D L f U V H) (hs : -9*f = w+8*e*V+8*e*Z)
    (hc : c = 108*L+144*e*f+64*e^2*V-8*e*w) :
    let l := L.eval 0
    let k := 1-l*e.eval 0
    Z.eval 0 = l^3*k ∧ w.eval 0 = l^2*(1+8*k^2) ∧
    c.eval 0 = l*(20+24*k+64*k^3) ∧ R.eval 0 = Z.eval 0-g.eval 0*w.eval 0 ∧
    t = w.eval 0-g.eval 0*c.eval 0 ∧ d = l^4+8*(g.eval 0)^2*w.eval 0-16*g.eval 0*Z.eval 0 := by
  obtain ⟨hf,hv,hu,_⟩ := a.origin
  have hz := congrArg (eval 0) h.first
  have hw := congrArg (eval 0) hs
  have hr := congrArg (eval 0) h.divide
  have ht := congrArg (eval 0) h.ww
  have hd := congrArg (eval 0) h.uu
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_neg,eval_ofNat,hf,hv,hu] at hz hw hr ht hd
  have z : Z.eval 0 = (L.eval 0)^3*(1-L.eval 0*e.eval 0) := by linear_combination -hz
  have v : w.eval 0 = (L.eval 0)^2*(1+8*(1-L.eval 0*e.eval 0)^2) := by
    rw [z] at hw
    linear_combination -hw
  refine ⟨z,v,?_,?_,?_,?_⟩
  · simp only [hc,eval_add,eval_sub,eval_pow,eval_ofNat,eval_mul,hf,hv,v]
    ring
  · linear_combination -hr
  · linear_combination -ht
  · linear_combination -hd + 16*g.eval 0*hr

def dilate (s : K) : K[X] →+* K[X] := compRingHom (C s*X)

@[simp] theorem dilate_C (s x : K) : dilate s (C x) = C x := C_comp

theorem dilate_linear (hv : V.natDegree ≤ 1) (s : K) :
    dilate s V = C (V.eval 0)+C (s*V.coeff 1)*X := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hv]
  rw [map_add,map_mul,dilate_C,dilate_C,coeff_zero_eq_eval_zero,map_mul]
  change C (V.coeff 1)*X.comp (C s*X) + _ = _
  rw [X_comp]
  ring

theorem slope_ne (h : g.natDegree = 1) : g.coeff 1 ≠ 0 := by
  rw [← h,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < g.natDegree by omega))

end J2.ThreeEightyFour.Atlas
