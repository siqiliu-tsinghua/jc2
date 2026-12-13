module

public import J2.Eleven.Frame
public import J2.Eleven.Angle
public import J2.Coefficients.Translation

/-! # Reading both variations before the outer translation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R W : Plane K} {J β : K} {n γ i j : ℕ}
open Moment Residue Light

theorem raw_rows (he : x K^3 ∣ localJac 3 4 P Q-MvPolynomial.C J*y K) :
    4*derivative (border P)*border Q-3*border P*derivative (border Q) = C (-J)*X ∧
    Variation 6 (border P) (border Q) (coeffX P 1) (coeffX Q 1) ∧
    Second (border P) (border Q) (coeffX P 1) (coeffX Q 1) (coeffX P 2) (coeffX Q 2) := by
  have hb := coeffX_eq he (by decide : 0 < 3)
  rw [coeffX_zero,coeffX_zero] at hb
  rw [border_localJac,map_mul,border_C,border_y] at hb
  push_cast at hb
  refine ⟨by rw [map_neg]; linear_combination -hb,?_⟩
  rw [show MvPolynomial.C J*y K = x K^0*vertical (C J*X) by simp] at he
  have h₁ := coeffX_eq he (by decide : 1 < 3)
  have h₂ := coeffX_eq he (by decide : 2 < 3)
  rw [coeffX_x_vertical] at h₁ h₂
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁ h₂
  norm_num at h₁ h₂
  unfold Variation Second
  push_cast
  constructor
  · linear_combination h₁
  · linear_combination h₂

theorem Frame.degree (h : Frame n P) (hp : border P = (X^11*(X-C β))^n)
    (hβ : β ≠ 0) : (border (angular n P)).natDegree = 3*n := by
  refine le_antisymm (by simpa using h.vertical.horizontal_degree 0) ?_
  apply le_natDegree_of_ne_zero
  rw [← slice_border,h.slice hp,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
  exact pow_ne_zero _ (neg_ne_zero.mpr hβ)

theorem Frame.linear_ne [CharZero K] (h : Frame 3 P)
    (hp : border P = (X^11*(X-C β))^3) (hβ : β ≠ 0) : coeffX (angular 3 P) 1 ≠ 0 := by
  intro he
  have hh := congrArg (fun p => coeff p (3*3)) he
  rw [coeffX_coeff,← slice_coeff,h.slice hp,coeff_zero] at hh
  have hz := congrArg (fun p => p.eval 0) (derivative_pow (X-C β) 3)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hz
  simp [hh] at hz
  exact hβ hz

theorem translated_exclude [CharZero K] [IsAlgClosed K] (h : Column P Q f J)
    (hp : Frame 3 P) (hq : Frame 4 Q) {u : Polynomial K} (hu : u.eval 0 = 0)
    (hb : (3*border (translateY u (angular 3 P))*coeffX (translateY u (angular 3 P)) 2-
      coeffX (translateY u (angular 3 P)) 1^2).natDegree ≤ 12) : False := by
  obtain ⟨β,hβ,hf⟩ := h.shape
  have h₁ := h.first.trans (congrArg (· ^ 3) hf)
  have h₂ := h.second.trans (congrArg (· ^ 4) hf)
  have hj := frame_equation h hp hq
  obtain ⟨h₀,hl,hs⟩ := raw_rows (P := angular 3 P) (Q := angular 4 Q) (J := J)
    (by rw [hj,sub_self]; exact dvd_zero _)
  have ha : Angle (border (angular 3 P)) (border (angular 4 Q)) (-J) :=
    ⟨hp.degree h₁ hβ,hq.degree h₂ hβ,by simpa using hp.vanish (i := 0) (by decide),
      by simpa using hq.vanish (i := 0) (by decide),neg_ne_zero.mpr h.jn,h₀⟩
  rw [translateY_border hu] at hb
  exact ha.exclude (hp.vanish (by decide)) (hq.vanish (by decide))
    (hp.vanish (by decide)) (hq.vanish (by decide)) hl hs (hp.vertical.horizontal_degree 1)
    (hp.linear_ne h₁ hβ) (hp.vertical.horizontal_degree 2)
    (translateY_first hu _) (translateY_second hu _) hb

end J2.Eleven
