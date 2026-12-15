module

public import J2.TwoNinetyFour.Opposite
public import J2.Poles.Rescale

/-! # The degree-four residual factor cannot take opposite endpoint values -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial Poles

variable {K : Type*} [Field K] {A B L M T F S : Polynomial K}
    {a b c d e g u v w z : K}

open TwoTwentyEight SexticClock

variable [CharZero K]

theorem quartic_form (hd : A.natDegree ≤ 4) (h₀ : A.eval 0 = -1) (h₁ : A.eval 1 = 1) :
    ∃ a b c, A = quartic a b c := by
  obtain ⟨L,hL⟩ := LightEight.at_both (F := A-V K) (by norm_num [h₀,V]) (by norm_num [h₁,V])
  have hl : L.natDegree ≤ 2 := by
    by_cases hn : L = 0
    · simp [hn]
    have hV : (V K).natDegree ≤ 4 := by unfold V; compute_degree; decide
    have he := (natDegree_sub_le A (V K)).trans (max_le hd hV)
    rw [hL,natDegree_mul span_monic.ne_zero hn,span_degree] at he
    omega
  obtain ⟨b,a,c,rfl⟩ := degree_two hl
  exact ⟨a,b,c,by rw [quartic,← hL]; ring⟩

theorem contradiction (h : Clock 6 14 (span K^5*M) S 1) (hm : M.natDegree ≤ 4)
    (hn : M.eval 1 ≠ 0) (hv : M.eval 0 = -M.eval 1) : False := by
  have h₀ := (h.at_root (z := 0) (by simp [IsRoot,span])).1
  have h₁ := (h.at_root (z := 1) (by simp [IsRoot,span])).1
  obtain ⟨T,rfl⟩ := LightEight.at_both h₀ h₁
  have ht : T.natDegree ≤ 4 := by
    have hT : T ≠ 0 := right_ne_zero_of_mul h.nonzero
    have hd : (span K*T).natDegree = 2+T.natDegree :=
      (natDegree_mul span_monic.ne_zero hT).trans (by rw [span_degree])
    have hf := natDegree_mul (span_monic.pow 5).ne_zero (right_ne_zero_of_mul h.nz)
    rw [natDegree_pow,span_degree] at hf
    have := h.degree (by omega) (by omega)
    omega
  let A := C (M.eval 1)⁻¹*M
  let B := C 16*T
  have ha : A.eval 0 = -1 := by simp [A,hv,hn]
  have hb : A.eval 1 = 1 := by simp [A,hn]
  have he : relation A B = 0 := by
    have he := h.eqn
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_span] at he
    norm_num [map_ofNat] at he
    simp only [relation,A,B,derivative_C_mul]
    rw [map_ofNat]
    apply mul_left_cancel₀ (span_monic.pow 5).ne_zero
    linear_combination 16*C (M.eval 1)⁻¹*he
  have ha' := congrArg (eval 0) he
  have hb' := congrArg (eval 1) he
  norm_num [relation,ha,hb,V,span] at ha' hb'
  obtain ⟨a,b,c,ea⟩ := quartic_form ((natDegree_C_mul_le ..).trans hm) ha hb
  obtain ⟨d,e,g,eb⟩ := quartic_form ((natDegree_C_mul_le ..).trans ht)
    (show B.eval 0 = -1 by linear_combination ha'/16)
    (show B.eval 1 = 1 by linear_combination hb'/16)
  change relation (C (M.eval 1)⁻¹*M) (C 16*T) = 0 at he
  rw [ea,eb,expand] at he
  exact incompatible ((mul_eq_zero.mp he).resolve_left span_monic.ne_zero)

theorem opposite (h : Clock 6 14 F S 1) (hz : z ≠ w)
    (hf : F = (X-C z)^5*((X-C w)^5*M))
    (hm : M.natDegree = 4) (hn : M.eval w ≠ 0) (he : M.eval z = -M.eval w) : False := by
  let t := w-z
  have ht : t ≠ 0 := sub_ne_zero.mpr hz.symm
  let A := Good.dilate t (M.comp (X+C z))
  have ha : A.natDegree ≤ 4 :=
    (Good.dilate_degree ..).trans_eq (by rw [natDegree_comp,hm,natDegree_X_add_C,mul_one])
  have hw : A.eval 1 = M.eval w := by
    change ((M.comp (X+C z)).comp (C t*X)).eval _ = _
    simp [eval_comp,t]
  have hv : A.eval 0 = M.eval z := by
    change ((M.comp (X+C z)).comp (C t*X)).eval _ = _
    simp [eval_comp]
  have hc := scaled_clock ht (h.translate_one z) 10
  have hh : scaled t 10 (F.comp (X+C z)) = span K^5*A := by
    have hd : C (t^10)⁻¹*C t^10 = 1 := by
      rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ht),map_one]
    rw [scaled,hf,mul_comp,mul_comp,pow_comp,pow_comp,sub_comp,sub_comp,C_comp,C_comp,
      X_comp,add_sub_cancel_right,show X+C z-C w = X-C t by rw [show t = w-z from rfl,map_sub]; ring,
      map_mul,map_mul,map_pow,map_pow,map_sub,Good.dilate_C,Good.dilate_X]
    rw [span]
    unfold A
    linear_combination X^5*(X-1)^5*Good.dilate t (M.comp (X+C z))*hd
  rw [hh] at hc
  exact contradiction hc ha (hw.trans_ne hn) (by rw [hv,hw,he])

end J2.TwoNinetyFour
