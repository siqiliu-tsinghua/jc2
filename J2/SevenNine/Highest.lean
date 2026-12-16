module

public import J2.SevenNine.Lead

/-! # The highest bracket and the first parity condition in one variable -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

variable {l t : ℤ} {w h : Polynomial K}
local notation "ω" => dir 2 1

def Tilt (f g : K[X]) (j : K) : Prop :=
  2*(9*derivative f*g-7*f*derivative g) = C j*X^6

structure Crest (f g r : K[X]) (s j b : K) : Prop where
  fp : f.natDegree ≤ 3
  gp : g.natDegree ≤ 4
  rp : r.natDegree ≤ 1
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  jn : j ≠ 0
  tilt : Tilt f g j
  extra : 2*X*(2*derivative f*r-7*f*derivative r)+(13*X*derivative f-42*f)*r-
    C s*(13*X*derivative g-54*g) = C (-3*j*b)*X^4

namespace Model
variable (d : Model P Q R u G s J)
include d

theorem even :
    2*arg u*jac P R+op u P*R-MvPolynomial.C s*op u Q =
      MvPolynomial.C J*(-3*arg u*along G-along G^3) := by
  simpa only [jac_C_left,add_zero] using d.source.even

theorem odd :
    2*jac P Q-MvPolynomial.C s*op u R =
      MvPolynomial.C J*(arg u+3*along G^2) := by
  have he : op u (MvPolynomial.C s) = 0 := by simp [op]
  simpa only [he,jac_C_left,mul_zero,zero_mul,add_zero] using d.source.odd

theorem angle : Tilt (line 7 P) (line 9 Q) J := by
  have hp : Lead P 7 (line 7 P) := ⟨d.ph,rfl⟩
  have hq : Lead Q 9 (line 9 Q) := ⟨d.qh,rfl⟩
  have hr : Lead R 2 (line 2 R) := ⟨d.rh,rfl⟩
  have hh := ((hp.jac hq).two.sub (Lead.low ((hr.op d.ud).scale s).bound (by decide))).eq
    (((lead_arg d.ud).add (Lead.low (((lead_G d.gd).pow 2).three.bound) (by decide))).scale J)
    d.odd
  norm_num [Tilt] at hh ⊢
  exact hh

theorem crest : Crest (line 7 P) (line 9 Q) (line 2 R) s J (G.coeff 3) := by
  have hp : Lead P 7 (line 7 P) := ⟨d.ph,rfl⟩
  have hq : Lead Q 9 (line 9 Q) := ⟨d.qh,rfl⟩
  have hr : Lead R 2 (line 2 R) := ⟨d.rh,rfl⟩
  refine ⟨line_degree _ (by decide),line_degree _ (by decide),line_degree _ (by decide),
    ?_,?_,d.jn,d.angle,?_⟩
  · rw [line_coeff (j := 7) _ (by decide),← slice_coeff,d.pm,coeff_one_zero]
  · rw [line_coeff (j := 9) _ (by decide),← slice_coeff,d.qm,coeff_one_zero]
  have hg := lead_G d.gd
  have hl := ((((lead_arg d.ud).two.mul (hp.jac hr)).add ((hp.op d.ud).mul hr)).sub
    ((hq.op d.ud).scale s))
  have ht := (((((lead_arg d.ud).three.neg).mul hg).sub
    (Lead.low (hg.pow 3).bound (by decide))).scale J)
  have hh := hl.eq ht (by rw [d.even,neg_mul])
  apply mul_left_cancel₀ (pow_ne_zero 5 (X_ne_zero (R := K)))
  norm_num [map_neg,map_mul,map_ofNat] at hh ⊢
  linear_combination hh

end Model

end J2.SevenNine
