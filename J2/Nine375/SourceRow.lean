module

public import J2.Nine375.Correction
public import J2.Residue.Amplitude

/-! # The unique eighth row of the corrected bracket and its residue at infinity -/

@[expose] public section
noncomputable section
namespace J2.Nine375
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {b J u : K} {f S T U : K[X]}

def solution (b : K) :=
  728*C b^6-13104*C b^5*X^8+49140*C b^4*X^16-84240*C b^3*X^24+
    75816*C b^2*X^32-34992*C b*X^40+6561*X^48

set_option maxHeartbeats 600000 in
theorem differential (hf : f = X*(X^8-C b)) :
    3*f*derivative (solution b)-16*derivative f*solution b = C (11648*b^7) := by
  rw [hf,solution]
  norm_num [derivative_mul,derivative_pow,map_ofNat]
  ring

theorem unique_row [CharZero K] (hn : f ≠ 0) (hd : f.natDegree = 9)
    (hz : f.rootMultiplicity 0 = 1) (hf : f = X*(X^8-C b))
    (hs : 12*f^4*derivative S-52*S*derivative (f^4) = 4*C J*f^15) :
    C (11648*b^7)*S = C J*f^12*solution b := by
  have he : RowRel 12 52 (f^4) (C (11648*b^7)*S-C J*f^12*solution b) := by
    unfold RowRel
    norm_num only [Int.cast_ofNat,map_sub,derivative_mul,derivative_C,
      derivative_pow,Nat.reduceSub,Nat.cast_ofNat,map_ofNat,zero_mul,zero_add] at hs ⊢
    linear_combination C (11648*b^7)*hs - 4*C J*f^15*differential hf
  by_contra hh
  have := he.orders (by decide) (pow_ne_zero _ hn) (sub_ne_zero.mpr hh)
    (by rw [natDegree_pow,hd]; decide) 0
  rw [order_pow hn,hz] at this
  omega

theorem expand (h : Amplitude S T u) (hn : U ≠ 0) :
    Amplitude (U*S) (U*T) u := by
  obtain ⟨R,hr,he,hR⟩ := h
  have hs : S ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hr; omega
  refine ⟨U*R,natDegree_mul_le.trans_lt (by rw [natDegree_mul hn hs]; omega),?_,?_⟩
  · rw [natDegree_mul hn hs,leadingCoeff_mul,
      show U.natDegree+S.natDegree-1 = U.natDegree+(S.natDegree-1) by omega,
      coeff_mul_add_eq_of_natDegree_le le_rfl (show R.natDegree ≤ S.natDegree-1 by omega),
      coeff_natDegree,he]
    ring
  rw [← mul_sub]
  exact mul_dvd_mul (dvd_refl _) hR

theorem rational_amplitude (b : K) :
    Amplitude (X*(X^8-C b)^3) (solution b) (-1134*b^3) := by
  have hm := monic_X.mul ((monic_X_pow_sub_C b (by decide : (8:ℕ) ≠ 0)).pow 3)
  have hd : (X*(X^8-C b)^3).natDegree = 25 := by
    rw [natDegree_mul X_ne_zero ((monic_X_pow_sub_C b (by decide : (8:ℕ) ≠ 0)).pow 3).ne_zero,
      natDegree_X,natDegree_pow,natDegree_X_pow_sub_C]
  let R := C (728*b^6)-C (2898*b^5)*X^8+C (3213*b^4)*X^16-C (1134*b^3)*X^24
  refine ⟨R,?_,?_,6561*X^23-15309*C b*X^15+10206*C b^2*X^7,?_⟩
  · rw [hd]
    apply Nat.lt_succ_of_le
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp only [R,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow]
    split_ifs <;> first | omega | ring
  · rw [hd,hm.leadingCoeff]
    simp only [R,coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow]
    norm_num
  unfold solution R
  simp only [map_mul,map_pow,map_ofNat]
  ring

theorem contradiction [CharZero K] (hn : f ≠ 0) (hd : f.natDegree = 9)
    (hz : f.rootMultiplicity 0 = 1) (hf : f = X*(X^8-C b)) (hb : b ≠ 0) (hJ : J ≠ 0)
    (hs : 12*f^4*derivative S-52*S*derivative (f^4) = 4*C J*f^15)
    (hv : Amplitude (f^20) (X^2*f^5*S) 0) : False := by
  have ht := unique_row hn hd hz hf hs
  have hw := (expand (rational_amplitude b)
    (U := X^2*f^17) (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn))).scale J
  rw [show X^2*f^17*(X*(X^8-C b)^3) = f^20 by
      rw [show 20 = 17+3 by rfl,pow_add]
      conv_rhs => rhs; rw [hf,mul_pow]
      ring] at hw
  have hr := hv.scale (11648*b^7)
  rw [show C (11648*b^7)*(X^2*f^5*S) = C J*(X^2*f^17*solution b) by
    linear_combination X^2*f^5*ht] at hr
  have ha := hw.unique hr
  rw [mul_zero] at ha
  exact mul_ne_zero hJ (mul_ne_zero (by norm_num) (pow_ne_zero 3 hb)) ha

end J2.Nine375
