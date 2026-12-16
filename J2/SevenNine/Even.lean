module

public import J2.SevenNine.Parity

/-! # Vanishing of the two remaining odd coefficients and of the centering translation -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

variable {l t : ℤ} {w h : Polynomial K}
local notation "ω" => dir 2 1

variable [CharZero K]

namespace Model
variable (o : Model P Q R u G s J)
include o

private theorem descend (hs : s = 0) (hg : G.natDegree ≤ 2) (hr : Bound ω R l)
    (hl : 0 ≤ l) (hl' : l ≤ 1) : Bound ω R (l-1) := by
  let F := line 7 P
  let w := line l R
  have hf : Lead P 7 F := ⟨o.ph,rfl⟩
  have hw : Lead R l w := ⟨hr,rfl⟩
  have hG : Lead (along G) (4+l) (line (4+l) (along G)) :=
    ⟨(along_bound2 hg).mono (by omega),rfl⟩
  have he := o.even
  rw [hs,map_zero,zero_mul,sub_zero,neg_mul] at he
  have h₁ := (lead_arg o.ud).two.mul (hf.jac hw)
  have h₂ := (hf.op o.ud).mul hw
  rw [show 13+(7+l-3) = 7+10+l by omega] at h₁
  have h₃ := (lead_arg o.ud).three.neg.mul hG
  rw [show 13+(4+l) = 7+10+l by omega] at h₃
  have h₄ := (along_bound2 hg).pow 3
  have hh := (h₁.add h₂).eq ((h₃.sub (Lead.low h₄ (by omega))).scale J) he
  have heq : 2*X*((l:K[X])*derivative F*w-7*F*derivative w)+(13*X*derivative F-42*F)*w =
      C J*(-(3*X)*line (4+l) (along G)) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (X_ne_zero (R := K)))
    norm_num at hh
    linear_combination hh
  have h₀ : F.eval 0 = 1 := (coeff_zero_eq_eval_zero _).symm.trans o.crest.f0
  have ht := congrArg (Polynomial.eval 0) heq
  have hw₀ : w.eval 0 = 0 := by
    norm_num [h₀] at ht
    exact ht
  have hd : w.natDegree ≤ 0 := line_degree R (by omega)
  have hz : w = 0 := (eq_C_of_natDegree_eq_zero (by omega : w.natDegree = 0)).trans (by rw [coeff_zero_eq_eval_zero,hw₀,map_zero])
  rw [hz] at hw
  exact hw.lower

theorem even_pair : s = 0 ∧ R = 0 ∧ G = 0 := by
  obtain ⟨hs,hr,hg⟩ := o.crest.parity
  have hu : G.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 3 ∨ G.natDegree < i by have := o.gd; omega) with rfl|hi
    · exact hg
    exact coeff_eq_zero_of_natDegree_lt hi
  have hh := o.descend (l := 1) hs hu (Lead.lower ⟨o.rh,hr⟩) (by decide) (by decide)
  have ht := o.descend (l := 0) hs hu hh (by decide) (by decide)
  have hR : R = 0 := by
    by_contra hn
    obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hn
    have := ht d hd
    rw [wt_dir] at this
    omega
  refine ⟨hs,hR,?_⟩
  have he := o.even
  simp only [hs,hR,map_zero,jac,mul_zero,zero_mul,add_zero,sub_zero] at he
  have h₁ := (mul_eq_zero.mp he.symm).resolve_left (MvPolynomial.C_ne_zero.mpr o.jn)
  have h₂ := congrArg (MvPolynomial.pderiv 1) h₁
  rw [map_sub,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,rise_dy,along_dy,
    MvPolynomial.pderiv_pow,along_dy,map_zero] at h₂
  by_contra hn
  have h₃ : along G ≠ 0 := along_ne hn
  have hc : (MvPolynomial.pderiv (1 : Fin 2)) (3 : Plane K) = 0 := by
    rw [show (3 : Plane K) = MvPolynomial.C (3 : K) by rw [map_ofNat],MvPolynomial.pderiv_C]
  norm_num [h₃,x,hc] at h₂

end Model

structure Mid (P Q : Plane K) (u : K[X]) (J : K) : Prop where
  ph : Bound ω P 7
  qh : Bound ω Q 9
  pm : slice P 7 = 1
  qm : slice Q 9 = 1
  un : u.eval 0 ≠ 0
  ud : u.natDegree ≤ 5
  jn : J ≠ 0
  lp : Limit 7 u P
  lq : Limit 9 u Q
  equation : 2*jac P Q = MvPolynomial.C J*arg u
  crown : Crown (entry P 1 5) (entry P 2 3) (entry P 3 1) (entry Q 1 7)
    (entry Q 2 5) (entry Q 3 3) (entry Q 4 1) J

theorem Model.mid (o : Model P Q R u G s J) : Mid P Q u J := by
  obtain ⟨hs,hr,hg⟩ := o.even_pair
  obtain ⟨hp,hq⟩ := o.original hg
  refine ⟨o.ph,o.qh,o.pm,o.qm,o.un,o.ud,o.jn,hp,hq,?_,?_⟩
  · simpa [hs,hg] using o.odd
  have ht := o.crest.crown
  rw [line_coeff (j := 5) _ (by decide),line_coeff (j := 3) _ (by decide),
    line_coeff (j := 1) _ (by decide),line_coeff (j := 7) _ (by decide),
    line_coeff (j := 5) _ (by decide),line_coeff (j := 3) _ (by decide),
    line_coeff (j := 1) _ (by decide)] at ht
  exact ht

end J2.SevenNine
