module

public import J2.Eightfold.Auxiliary

/-! # The two possible shapes of the light quartic -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {L H p R : Polynomial K} {a b c d : K}

omit [CharZero K] in
theorem square_shape (hp : p.natDegree ≤ 2) (hR : R = C a*p^2+C b*X^4)
    (hr : R.coeff 0 = 1) : Shapes (R.coeff 1) (R.coeff 2) (R.coeff 3) (R.coeff 4) := by
  have hz : p.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  left
  rw [hR,sq p] at hr ⊢
  norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_product,Finset.sum_range_succ,hz] at hr ⊢
  linear_combination (8*a*p.coeff 1*(a*p.coeff 0*p.coeff 1^2-2*p.coeff 2))*hr

omit [CharZero K] in
theorem linear_shape (hl : L.natDegree = 1) (hR : R = C c*(L*(C a+C b*X^2*L)))
    (hr : R.coeff 0 = 1) : Shapes (R.coeff 1) (R.coeff 2) (R.coeff 3) (R.coeff 4) := by
  have hz (i : ℕ) (hi : 1 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  right
  have hR' : R = C (c*a)*L + C (c*b)*(X^2*(L*L)) := by rw [hR,map_mul,map_mul]; ring
  rw [hR'] at hr ⊢
  norm_num [coeff_add,coeff_C_mul,coeff_X_pow_mul'] at hr ⊢
  norm_num [coeff_product,Finset.sum_range_succ]
  simp (disch := decide) only [hz,mul_zero,zero_mul,zero_add,add_zero]
  constructor
  · linear_combination -2*c*b*L.coeff 0*L.coeff 1*hr
  · linear_combination -c*b*L.coeff 1^2*(c*a*L.coeff 0+1)*hr

theorem cubic_split [IsAlgClosed K] (hl : L.natDegree = 1) (hh : H.natDegree = 3)
    (he : 3*p^2 = 4*H-C d*X^4*L^2) :
    ∃ a b : K, H = C a+C b*X^2*L := by
  have hn : H ≠ 0 := by intro h; rw [h,natDegree_zero] at hh; contradiction
  have ln : L ≠ 0 := by intro h; rw [h,natDegree_zero] at hl; contradiction
  have hd : d ≠ 0 := by
    intro hd
    rw [hd,map_zero,zero_mul,zero_mul,sub_zero] at he
    have ht := congrArg natDegree he
    rw [← map_ofNat (C : K →+* Polynomial K),← map_ofNat (C : K →+* Polynomial K),
      natDegree_C_mul (by norm_num),natDegree_C_mul (by norm_num),natDegree_pow,hh] at ht
    omega
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-d/3) (by decide : 0 < 2)
  have ht' : t ≠ 0 := fun h => div_ne_zero (neg_ne_zero.mpr hd) (by norm_num : (3:K) ≠ 0)
    (ht.symm.trans (by rw [h]; norm_num))
  let V := C t*X^2*L
  have hv : V.natDegree = 3 := by
    rw [show V = _ from rfl,natDegree_mul (mul_ne_zero (C_ne_zero.mpr ht')
      (pow_ne_zero _ X_ne_zero)) ln,natDegree_C_mul ht',natDegree_X_pow,hl]
  have hp : 3*((p-V)*(p+V)) = 4*H := by
    have ht₁ : 3*C t^2 = -C d := by
      have hh := congrArg (C : K →+* Polynomial K) (show 3*t^2 = -d by rw [ht]; ring)
      rw [map_mul,map_ofNat,map_pow,map_neg] at hh
      exact hh
    unfold V
    linear_combination he-X^4*L^2*ht₁
  have ht' : (p-V).natDegree+(p+V).natDegree = 3 := by
    have hn' : (p-V)*(p+V) ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hp
      exact mul_ne_zero (by norm_num) hn hp.symm
    have hd' := congrArg natDegree hp
    rw [← map_ofNat (C : K →+* Polynomial K),← map_ofNat (C : K →+* Polynomial K),
      natDegree_C_mul (by norm_num),natDegree_C_mul (by norm_num),
      natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),hh] at hd'
    exact hd'
  have ht'' := natDegree_sub_le (p+V) (p-V)
  rw [show p+V-(p-V) = C (2:K)*V by rw [map_ofNat]; ring,natDegree_C_mul (by norm_num),hv] at ht''
  have hw : ∃ r s : K, (p-V)*(p+V) = C r+C s*X^2*L := by
    rcases (show (p-V).natDegree = 0 ∨ (p+V).natDegree = 0 by omega) with h|h
    · obtain ⟨z,hz⟩ := natDegree_eq_zero.mp h
      refine ⟨z^2,2*z*t,?_⟩
      rw [show p+V = p-V+2*V by ring,← hz,map_pow,map_mul,map_mul,map_ofNat]
      unfold V
      ring
    · obtain ⟨z,hz⟩ := natDegree_eq_zero.mp h
      refine ⟨z^2,-2*z*t,?_⟩
      rw [show p-V = p+V-2*V by ring,← hz,map_pow,map_mul,map_mul,map_neg,map_ofNat]
      unfold V
      ring
  obtain ⟨r,s,hs⟩ := hw
  rw [hs] at hp
  refine ⟨3*r/4,3*s/4,?_⟩
  apply mul_left_cancel₀ (show (4:Polynomial K) ≠ 0 by norm_num)
  rw [mul_add,← mul_assoc,← mul_assoc,← map_ofNat (C : K →+* Polynomial K),
    ← map_mul,← map_mul,show (4:K)*(3*r/4) = 3*r by ring,show (4:K)*(3*s/4) = 3*s by ring,
    map_ofNat,map_mul,map_mul,map_ofNat]
  linear_combination -hp

theorem shape [IsAlgClosed K] {M : Polynomial K}
    (hm : M.natDegree = 4) (hl : L ≠ 0) (hd : L.natDegree ≤ 1)
    (hM : M = L*H) (he : 3*p^2 = 4*H-C d*X^4*L^2) (hR : R = C c*M)
    (hr : R.coeff 0 = 1) : Shapes (R.coeff 1) (R.coeff 2) (R.coeff 3) (R.coeff 4) := by
  have hn : H ≠ 0 := by intro h; rw [hM,h,mul_zero,natDegree_zero] at hm; contradiction
  rw [hM,natDegree_mul hl hn] at hm
  rw [hM] at hR
  rcases hd.eq_or_lt with hd|hd
  · obtain ⟨a,b,h⟩ := cubic_split hd (by omega) he
    exact linear_shape hd (by rw [hR,h]) hr
  · obtain ⟨l,hl⟩ := natDegree_eq_zero.mp (show L.natDegree = 0 by omega)
    rw [← hl] at hR he
    have hp : p.natDegree ≤ 2 := by
      have hdeg := (congrArg natDegree he).le.trans (natDegree_sub_le _ _)
      have hv := natDegree_mul_le (p := C d*X^4) (q := C l^2)
      have ht := natDegree_mul_le (p := C d) (q := (X:Polynomial K)^4)
      rw [natDegree_pow,natDegree_C] at hv
      rw [natDegree_C,natDegree_X_pow] at ht
      rw [← map_ofNat (C : K →+* Polynomial K),← map_ofNat (C : K →+* Polynomial K),
        natDegree_C_mul (by norm_num),natDegree_C_mul (by norm_num),natDegree_pow] at hdeg
      omega
    apply square_shape (a := 3*c*l/4) (b := c*d*l^3/4) hp _ hr
    apply mul_left_cancel₀ (show (4:Polynomial K) ≠ 0 by norm_num)
    rw [hR,mul_add,← mul_assoc _ (C (3*c*l/4)),← mul_assoc _ (C (c*d*l^3/4)),
      ← map_ofNat (C : K →+* Polynomial K),← map_mul,← map_mul,
      show (4:K)*(3*c*l/4) = 3*c*l by ring,show (4:K)*(c*d*l^3/4) = c*d*l^3 by ring]
    simp only [map_mul,map_pow,map_ofNat]
    linear_combination -C c*C l*he

end J2.Eightfold
