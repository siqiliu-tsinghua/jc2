module

public import J2.FiveMixed.Eliminate
public import J2.FiveMixed.Operator
public import J2.Sixteen.Primitive
public import J2.Sixteen.Gap

/-! # An early reverse split kills the first correction on the mixed fivefold graph -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

open Sixteen

omit [IsAlgClosed K] [CharZero K] in
theorem first_degree (h : Fold.Lower 32 P) (u : K) :
    (coeffX (MvPolynomial.C u*focus 6 5 32 P) 1).natDegree ≤ 28 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  rw [entry_scale]
  by_contra hn
  obtain ⟨n,hn,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hn))
  have := h n hn
  rw [idx_eq_iff,wt_inward] at he
  rw [wt_inward] at this
  omega

namespace Mother

variable (h : Mother f L a b)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem near_top (hb : B.natDegree ≤ 7) :
    (f^2).coeff 32 = 1 ∧ (f^2).coeff 27 = -2*(a+2*b) ∧
    (f*((X^5-C b)*B)).coeff 28 = B.coeff 7 ∧
    (f*((X^5-C b)*B)).coeff 23 = B.coeff 2-(a+3*b)*B.coeff 7 := by
  rw [h.poly]
  have hh (i : ℕ) (hi : 7 < i) := coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
  norm_num [sq,mul_assoc,sub_mul,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',
    coeff_X_pow,coeff_C,hh]
  constructor <;> ring

omit [IsAlgClosed K] in
theorem gap_eq (hp : border P = f^2) (he : coeffX P 1 = f*((X^5-C b)*op a b A))
    (hb : (op a b A).natDegree ≤ 7) (hz : Gap P) :
    (9*a+4*b)*line A 10+a*b*line A 9 = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.near_top hb
  obtain ⟨hl,hh⟩ := op_low a b A
  unfold Gap at hz
  rw [hp,he,h₁,h₂,h₃,h₄,hl,hh] at hz
  change (9*a+4*b)*A.coeff 2+a*b*A.coeff 7 = 0
  apply mul_left_cancel₀ h.an
  rw [mul_zero]
  linear_combination -hz/30

theorem position (hc : Clock 14 4 f S 1) : positionForm a b = 0 := by
  obtain ⟨T,ht,hd⟩ := h.jet hc
  exact position_zero h.an (of_jet ht) (by rw [coeff_zero_eq_eval_zero,ht.value])
    (coeff_eq_zero_of_natDegree_lt (by omega))

theorem first_zero (hf : Face 2 3 4 14 16 P Q f J)
    (hl : ∀ z, f.rootMultiplicity z ≤ 2)
    (hb : Bound (dir (-1) 6) P 192) (hd : (coeffX P 1).natDegree ≤ 28)
    (hz : Gap P) : coeffX P 1 = 0 := by
  obtain ⟨A,ha,he⟩ := primitive hf hl hb
  have hh : coeffX P 1 = f*((X^5-C b)*op a b A) := by
    apply mul_left_cancel₀ X_ne_zero
    rw [he,h.theta,mul_left_comm]
  by_contra hn
  have hn' : (X^5-C b)*op a b A ≠ 0 := right_ne_zero_of_mul (hh.symm.trans_ne hn)
  have hd' := hd
  rw [hh,natDegree_mul hf.monic.ne_zero hn',natDegree_mul (left_ne_zero_of_mul hn')
    (right_ne_zero_of_mul hn'),hf.degree,natDegree_X_pow_sub_C] at hd'
  have ho : (op a b A).natDegree ≤ 7 := by omega
  obtain ⟨S,hc⟩ := hf.clock
  have hu : A.coeff 52 = 0 :=
    response_zero h.bn (h.position hc) (rows ha ho) (h.gap_eq hf.first hh ho hz)
  have ht := mul_ne_zero X_ne_zero hn
  have hnA : A ≠ 0 := fun hA => ht (by rw [he,hA]; simp [GD.theta,GD.radial])
  have hm : A.natDegree ≠ 52 := by
    intro hw
    rw [← hw,coeff_natDegree] at hu
    exact leadingCoeff_ne_zero.mpr hnA hu
  obtain ⟨hθ,hdeg⟩ := theta_degree (m := 13) (n := 4) hf.monic.ne_zero hnA
    (by rw [hf.degree]; omega)
  have hh' := congrArg natDegree he
  rw [natDegree_mul X_ne_zero hn,natDegree_mul hf.monic.ne_zero hθ,hdeg,
    hf.degree,natDegree_X] at hh'
  omega

end Mother

end J2.FiveMixed
