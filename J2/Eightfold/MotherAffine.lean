module

public import J2.Eightfold.MotherBezout
public import J2.Poles.Cancel
public import J2.NinetyNine.EightScale

/-! # Transport of the mother clock and the two amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial

variable {K : Type*} [Field K] {Q R f H S : Polynomial K} {a b d r : K}

theorem affine_quad (hq : Q.Monic) (hd : Q.natDegree = 2) (hn : d ≠ 0) (r : K) :
    ∃ s t : K, Q.comp (C d*X+C r) = C d^2*quad s t := by
  let x := Q.coeff 1
  let y := Q.coeff 0
  have hq' : Q = X^2+C x*X+C y := by
    have h₀ := hq.coeff_natDegree
    rw [hd] at h₀
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [hd]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₀,x,y,map_one]
    ring
  obtain ⟨s,hs⟩ : d^2 ∣ 2*d*r+x*d := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hn)).dvd
  obtain ⟨t,ht⟩ : d^2 ∣ r^2+x*r+y := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hn)).dvd
  refine ⟨s,t,?_⟩
  rw [hq',add_comp,add_comp,pow_comp,mul_comp,C_comp,C_comp,X_comp,quad]
  have hs' := congrArg (C : K →+* Polynomial K) hs
  have ht' := congrArg (C : K →+* Polynomial K) ht
  simp only [map_pow,map_mul,map_add,map_ofNat] at hs' ht'
  linear_combination X*hs'+ht'

theorem transport (he : clockOp H Q R = 1) {Y : Polynomial K}
    (hy : derivative Y = C d) :
    clockOp (H.comp Y) (Q.comp Y) (R.comp Y) = C d := by
  have ht := congrArg (fun p : Polynomial K => p.comp Y) he
  simp only [clockOp,sub_comp,mul_comp,ofNat_comp,one_comp] at ht
  simp only [clockOp,derivative_comp,hy]
  linear_combination C d*ht

theorem scale (he : clockOp (C d^2*H) (C d^2*Q) R = C d) (hd : d ≠ 0) :
    clockOp H Q R = C (d/d^4) := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (C_ne_zero.mpr hd))
  have hc : C d^4*C (d/d^4) = C d := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hd)]
  rw [hc]
  simp only [clockOp,derivative_mul,← map_pow,derivative_C] at he
  simp only [map_pow] at he
  unfold clockOp
  linear_combination he

theorem affine [CharZero K] (hq : Q.Monic) (hd : Q.natDegree = 2)
    (hr : R.natDegree = 8) (hne : a ≠ b)
    (he : clockOp ((X-C a)*(X-C b)) Q R = 1) (ha : Q.eval a ≠ 0)
    (ho : Angle.Opposite (Q.eval a) (Q.eval b)) : False := by
  let d := (a-b)/2
  let r := (a+b)/2
  let Y := C d*X+C r
  have hn : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  have hy : derivative Y = C d := by simp [Y]
  have ha' : Y.eval 1 = a := by simp [Y,r,d]; ring
  have hb' : Y.eval (-1) = b := by simp [Y,r,d]; ring
  have hh : ((X-C a)*(X-C b)).comp Y = C d^2*(X^2-1) := by
    have h₁ : C a = C r+C d := by rw [← map_add,show r+d = a by unfold r d; ring]
    have h₂ : C b = C r-C d := by rw [← map_sub,show r-d = b by unfold r d; ring]
    rw [mul_comp,sub_comp,sub_comp,X_comp,C_comp,C_comp,h₁,h₂]
    unfold Y
    ring
  obtain ⟨s,t,hq'⟩ := affine_quad hq hd hn r
  have ht := transport he hy
  rw [hh,hq'] at ht
  have h₁ := congrArg (eval (1:K)) hq'
  have h₂ := congrArg (eval (-1:K)) hq'
  simp only [eval_comp,eval_mul,eval_pow,eval_C,show (C d*X+C r).eval 1 = a from ha',
    show (C d*X+C r).eval (-1) = b from hb'] at h₁ h₂
  rw [h₁] at ha ho
  rw [h₂] at ho
  exact impossible (by rw [natDegree_comp,hr,show Y.natDegree = 1 by
    rw [show Y = _ from rfl,natDegree_add_C,natDegree_C_mul_X _ hn],mul_one])
    (scale ht hn) (right_ne_zero_of_mul ha) (Angle.Opposite.scale ho (pow_ne_zero _ hn))

variable [CharZero K] [IsAlgClosed K]

theorem reduced (h : Clock 2 3 f S 1) (hh : H.Monic) (hq : Q.Monic)
    (dh : H.natDegree = 2) (dq : Q.natDegree = 2) (hf : f = H^8*Q)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8) :
    ∃ R, R.natDegree = 8 ∧ clockOp H Q R = 1 := by
  have hm := hh.mul hq
  have hdiv : H*Q ∣ S := by
    apply NinetyNine.Eight.dvd_orders hm.ne_zero
    intro z
    have hz := ho z
    have h₀ := order_le_degree Q z
    rw [hf,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hh.ne_zero) hq.ne_zero),
      order_pow hh.ne_zero] at hz
    rw [rootMultiplicity_mul hm.ne_zero]
    by_cases hl : 0 < H.rootMultiplicity z+Q.rootMultiplicity z
    · have hr : f.IsRoot z := by
        rw [← rootMultiplicity_pos h.nz,hf,
          rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hh.ne_zero) hq.ne_zero),order_pow hh.ne_zero]
        omega
      have := (rootMultiplicity_pos h.nonzero).mpr (h.at_root hr).1
      omega
    omega
  obtain ⟨R,hr⟩ := hdiv
  have hn := h.nonzero
  rw [hr] at hn
  have dg : S.natDegree = 4+R.natDegree := by
    rw [hr,natDegree_mul hm.ne_zero (right_ne_zero_of_mul hn),hh.natDegree_mul hq,dh,dq]
  have df : f.natDegree = 18 := by rw [hf,(hh.pow _).natDegree_mul hq,natDegree_pow,dh,dq]
  have dd := h.degree (by omega) (by omega)
  refine ⟨R,by omega,?_⟩
  have he := h.eqn
  rw [hf,hr,derivative_mul,derivative_pow,derivative_mul,derivative_mul] at he
  norm_num [map_ofNat] at he
  apply mul_left_cancel₀ h.nz
  rw [hf,clockOp]
  linear_combination he

theorem no_pair (h : Clock 2 3 f S 1) (hf : f.Monic) (hd : f.natDegree = 18)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hne : a ≠ b) (ha : f.rootMultiplicity a = 8) (hb : f.rootMultiplicity b = 8)
    (hc : Angle.Opposite (amplitude f 8 a) (amplitude f 8 b)) : False := by
  let H := (X-C a)*(X-C b)
  have hm : H.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have dh : H.natDegree = 2 := by
    rw [show H = _ from rfl,(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),
      natDegree_X_sub_C,natDegree_X_sub_C]
  have hdv : H^8 ∣ f := by
    have hco := Residue.coprime_linear (z := a) (v := X-C b) (by simp [sub_ne_zero.mpr hne])
    rw [show H = _ from rfl,mul_pow]
    exact hco.pow.mul_dvd ((le_rootMultiplicity_iff hf.ne_zero).mp ha.ge)
      ((le_rootMultiplicity_iff hf.ne_zero).mp hb.ge)
  obtain ⟨Q,hQ⟩ := hdv
  have hq := (hm.pow 8).of_mul_monic_left (show (_*Q).Monic by rwa [← hQ])
  have dq : Q.natDegree = 2 := by
    rw [hQ,(hm.pow _).natDegree_mul hq,natDegree_pow,dh] at hd
    omega
  obtain ⟨R,hr,he⟩ := reduced h hm hq dh dq hQ ho
  have hx : Q.eval a ≠ 0 := by
    rw [hQ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hm.ne_zero) hq.ne_zero),
      order_pow hm.ne_zero] at ha
    have hl := order_le_degree Q a
    intro hz
    have := (rootMultiplicity_pos hq.ne_zero).mpr hz
    omega
  have h₁ : f = (X-C a)^8*((X-C b)^8*Q) := by rw [hQ,show H = _ from rfl,mul_pow,mul_assoc]
  have h₂ : f = (X-C b)^8*((X-C a)^8*Q) := by rw [h₁,mul_left_comm]
  rw [amplitude_factor h₁,amplitude_factor h₂,eval_mul,eval_mul,eval_pow,eval_pow,eval_sub,
    eval_sub,eval_X,eval_X,eval_C,eval_C,← neg_sub a b,neg_pow,show (-1:K)^8 = 1 by norm_num,
    one_mul] at hc
  exact affine hq dq hr hne he hx (Angle.Opposite.scale hc (pow_ne_zero _ (sub_ne_zero.mpr hne)))

end J2.Eightfold.Mother
