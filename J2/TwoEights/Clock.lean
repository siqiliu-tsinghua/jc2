module

public import J2.TwoEights.Normalize

/-! # Transporting the two eightfold roots to zero and one -/

@[expose] public section
noncomputable section
namespace J2.TwoEights
open Polynomial Poles

open TwoTwentyEight SexticClock Eightfold
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {M F S : K[X]} {z w : K}

theorem contradiction (h : Clock 3 11 (span K^8*M) S 1) (hm : M.natDegree ≤ 6)
    (hu : M.eval 0 ≠ 0) (hv : M.eval 1 ≠ 0)
    (ho : Angle.Opposite (M.eval 0) (M.eval 1)) : False := by
  have h₀ := (h.at_root (z := 0) (by simp [IsRoot,span])).1
  have h₁ := (h.at_root (z := 1) (by simp [IsRoot,span])).1
  obtain ⟨T,rfl⟩ := LightEight.at_both h₀ h₁
  have ht : T.natDegree ≤ 4 := by
    have hT : T ≠ 0 := right_ne_zero_of_mul h.nonzero
    have hd : (span K*T).natDegree = 2+T.natDegree :=
      (natDegree_mul span_monic.ne_zero hT).trans (by rw [span_degree])
    have hf := natDegree_mul (span_monic.pow 8).ne_zero (right_ne_zero_of_mul h.nz)
    rw [natDegree_pow,span_degree] at hf
    have := h.degree (by omega) (by omega)
    omega
  obtain ⟨k,z,hk,ha,hb,hz⟩ := coordinates hv ho
  let A := C k*M
  let B := C 13*T
  have he : relation A B = 0 := by
    have he := h.eqn
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_span] at he
    norm_num [map_ofNat] at he
    simp only [relation,A,B,derivative_C_mul]
    rw [map_ofNat]
    apply mul_left_cancel₀ (span_monic.pow 8).ne_zero
    linear_combination 13*C k*he
  have ha' := congrArg (eval 0) he
  have hb' := congrArg (eval 1) he
  have hn₀ : A.eval 0 ≠ 0 := by simp [A,hk,hu]
  have hn₁ : A.eval 1 ≠ 0 := by simp [A,hk,hv]
  norm_num [relation,V,span] at ha' hb'
  obtain ⟨a,b,c,d,e,ea⟩ := sextic_form ((natDegree_C_mul_le ..).trans hm)
    (z := z) (by simpa [A] using ha) (by simpa [A] using hb)
  obtain ⟨j,g,l,eb⟩ := TwoNinetyFour.quartic_form ((natDegree_C_mul_le ..).trans ht)
    (show B.eval 0 = -1 by
      apply mul_left_cancel₀ hn₀
      linear_combination -ha'/13)
    (show B.eval 1 = 1 by
      apply mul_left_cancel₀ hn₁
      linear_combination hb'/13)
  change relation (C k*M) (C 13*T) = 0 at he
  rw [ea,eb] at he
  exact (rows he).no_pair hz

theorem opposite (h : Clock 3 11 F S 1) (hz : z ≠ w)
    (hf : F = (X-C z)^8*((X-C w)^8*M))
    (hm : M.natDegree = 6) (hu : M.eval z ≠ 0) (hv : M.eval w ≠ 0)
    (ho : Angle.Opposite (M.eval z) (M.eval w)) : False := by
  let t := w-z
  have ht : t ≠ 0 := sub_ne_zero.mpr hz.symm
  let A := Good.dilate t (M.comp (X+C z))
  have ha : A.natDegree ≤ 6 :=
    (Good.dilate_degree ..).trans_eq (by rw [natDegree_comp,hm,natDegree_X_add_C,mul_one])
  have hw : A.eval 1 = M.eval w := by
    change ((M.comp (X+C z)).comp (C t*X)).eval _ = _
    simp [eval_comp,t]
  have h₀ : A.eval 0 = M.eval z := by
    change ((M.comp (X+C z)).comp (C t*X)).eval _ = _
    simp [eval_comp]
  have hc := scaled_clock ht (h.translate_one z) 16
  have hh : scaled t 16 (F.comp (X+C z)) = span K^8*A := by
    have hd : C (t^16)⁻¹*C t^16 = 1 := by
      rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ht),map_one]
    rw [scaled,hf,mul_comp,mul_comp,pow_comp,pow_comp,sub_comp,sub_comp,C_comp,C_comp,
      X_comp,add_sub_cancel_right,show X+C z-C w = X-C t by rw [show t = w-z from rfl,map_sub]; ring,
      map_mul,map_mul,map_pow,map_pow,map_sub,Good.dilate_C,Good.dilate_X]
    rw [span]
    unfold A
    linear_combination X^8*(X-1)^8*Good.dilate t (M.comp (X+C z))*hd
  rw [hh] at hc
  exact contradiction hc ha (h₀.trans_ne hu) (hw.trans_ne hv) (by rwa [h₀,hw])

end J2.TwoEights
