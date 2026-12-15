module

public import J2.MixedOrbit.System
public import J2.CubicOrbit.Vanishing

/-! # The remaining primitives vanish by their extreme coefficients -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour GD

variable {K : Type*} [Field K] [CharP K 61] {M T f h : K[X]} {z p r a c w : K}

open CubicOrbit

theorem second_zero (hz : z ≠ 0) (hd : M.natDegree ≤ 24)
    (g : Two (lead z) 0 0 M) : M = 0 := by
  by_contra hn
  let F := (X-1)^4*(X-C z)
  have hf : F.coeff 0 ≠ 0 := by simp [coeff_zero_eq_eval_zero,F,hz]
  have hh : lead z = X^2*F := by unfold lead F; ring
  have he : F*(M+2*X*derivative M) = 7*(2*F+X*derivative F)*M := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := K)))
    unfold Two at g
    rw [hh,derivative_mul,derivative_X_pow] at g
    norm_num at g
    rw [map_ofNat] at g
    linear_combination g
  let i := M.natTrailingDegree
  have hi : i ≤ 24 := (natTrailingDegree_le_natDegree M).trans hd
  have hm : M.coeff i ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hn
  have hv (j : ℕ) (hj : j < i) : M.coeff j = 0 := coeff_eq_zero_of_lt_natTrailingDegree hj
  have hs (j : ℕ) : (M+2*X*derivative M).coeff j = M.coeff j*(1+2*(j:K)) := by
    rw [coeff_add,mul_assoc,coeff_ofNat_mul]
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring
  have hu := congrArg (fun q : K[X] => q.coeff i) he
  rw [first_coeff _ _ i (fun j hj => by rw [hs,hv j hj,zero_mul]),
    first_coeff _ _ i hv,hs,coeff_ofNat_mul,coeff_add,coeff_ofNat_mul,coeff_X_mul_zero] at hu
  have hq : ((1+2*i:ℕ):K) = ((14:ℕ):K) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero hf hm)
    linear_combination hu
  have := CharP.natCast_injOn_Iio K 61 (show 1+2*i < 61 by omega) (by decide : 14 < 61) hq
  omega

theorem third_zero (hd : T.natDegree ≤ 23) (g : Three (lead z) 0 0 0 T) : T = 0 := by
  by_contra hn
  have hf : lead z ≠ 0 := fun he => by simpa [he] using degree z
  have he : GD.theta 4 1 (lead z) T = 0 := by
    rw [GD.theta_eq]
    unfold Three forcing at g
    norm_num at g ⊢
    linear_combination -g
  have ht := theta_top 4 1 (lead z) T
  rw [he,coeff_zero,degree] at ht
  have hh := (mul_eq_zero.mp ht.symm).resolve_right (leadingCoeff_ne_zero.mpr hn)
  have hh' := (mul_eq_zero.mp hh).resolve_right (leadingCoeff_ne_zero.mpr hf)
  have hq : ((28:ℕ):K) = (T.natDegree:K) := by
    norm_num at hh' ⊢
    exact sub_eq_zero.mp hh'
  have := CharP.natCast_injOn_Iio K 61 (by decide : 28 < 61)
    (show T.natDegree < 61 by omega) hq
  omega

theorem shallow (g : Local p f 0 0 h r a 0 c 0 0 w) (i : ℕ) (hi : i < 7) :
    (atRoot p (X*expand K 2 h)).coeff i = 0 := by
  have h₂ : (2:K) ≠ 0 := by simpa using small_cast (K := K) (i := 2) (by decide) (by decide)
  have h₃ : (3:K) ≠ 0 := by simpa using small_cast (K := K) (i := 3) (by decide) (by decide)
  have h₁₁ : (11:K) ≠ 0 := by simpa using small_cast (K := K) (i := 11) (by decide) (by decide)
  have h₀ : last p f 0 0 h 0 = 0 :=
    (mul_eq_zero.mp (g.tail.zero.trans (by ring))).resolve_left h₁₁
  have h₁ : last p f 0 0 h 1 = 0 := by rw [g.tail.one,h₀,mul_zero]
  have h₂' : last p f 0 0 h 2 = 0 :=
    (mul_eq_zero.mp (g.tail.two.trans (by rw [h₀,h₁]; ring))).resolve_left h₂
  have h₃' : last p f 0 0 h 3 = 0 :=
    (mul_eq_zero.mp (g.tail.three.trans (by rw [h₀,h₁,h₂']; ring))).resolve_left h₃
  have he : (atRoot p (OuterFour.row f 0 0 h 3)).coeff i = 0 := by
    by_cases hl : i < 3
    · exact g.low i hl
    interval_cases i
    · exact h₀
    · exact h₁
    · exact h₂'
    exact h₃'
  have hr : OuterFour.row f 0 0 h 3 = 3*(X*expand K 2 h) := by
    rw [OuterFour.row,map_zero]; ring
  rw [hr,atRoot,mul_comp,ofNat_comp,coeff_natCast_mul] at he
  rw [show ((3:ℕ):K) = 3 by norm_num] at he
  exact (mul_eq_zero.mp he).resolve_left h₃

theorem cubic_zero (hz : z ≠ 0) (hz' : z ≠ 1) (hd : h.natDegree ≤ 10) (he : h.eval z = 0)
    (ho : ∀ i < 7, (atRoot 1 (X*expand K 2 h)).coeff i = 0)
    (hi : ∀ i < 7, (atRoot 0 (X*expand K 2 h)).coeff i = 0) : h = 0 := by
  by_contra hn
  have hx : X^3 ∣ h := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have hu := hi (j*2+1) (by omega)
    rwa [atRoot,map_zero,add_zero,comp_X,coeff_X_mul,coeff_expand_mul (by decide)] at hu
  have hy : (X-C 1)^7 ∣ h := by
    have h₂ : (2:K) ≠ 0 := by simpa using small_cast (K := K) (i := 2) (by decide) (by decide)
    have hv : (derivative (X^2)).eval (1:K) ≠ 0 := by simpa [derivative_X_pow,one_add_one_eq_two] using h₂
    have hm := mul_ne_zero X_ne_zero ((expand_ne_zero (by decide : 0 < 2)).mpr hn)
    have hw : 7 ≤ (X*expand K 2 h).rootMultiplicity 1 := by
      rw [rootMultiplicity_eq_natTrailingDegree]
      have hc : (X*expand K 2 h).comp (X+C 1) ≠ 0 := by
        intro hc
        apply hm
        have hh := congrArg (fun q : K[X] => q.comp (X-C 1)) hc
        simpa [comp_assoc,add_comp] using hh
      by_contra! hl
      exact (coeff_natTrailingDegree_ne_zero.mpr hc) (ho _ hl)
    rw [rootMultiplicity_mul hm,rootMultiplicity_eq_zero (by simp),zero_add,
      expand_eq_comp_X_pow,order_comp hn hv,eval_X_pow,one_pow] at hw
    exact (le_rootMultiplicity_iff hn).mp hw
  have hc := Residue.coprime_linear (z := (1:K)) (v := X) (by simp)
  have hc' := Residue.coprime_linear (z := z) (v := (X-C 1)^7*X^3) (by simp [hz,sub_ne_zero.mpr hz'])
  have ha := natDegree_le_of_dvd (hc'.mul_dvd (dvd_iff_isRoot.mpr he)
    (hc.pow.mul_dvd hy hx)) hn
  rw [natDegree_mul (X_sub_C_ne_zero _) (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ X_ne_zero)),natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ X_ne_zero),natDegree_X_sub_C,natDegree_X_pow,natDegree_pow,natDegree_X_sub_C] at ha
  omega

end J2.MixedOrbit
