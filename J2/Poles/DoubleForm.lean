module

public import J2.Poles.EndForm

/-! # Double roots with s = 2r − 1

At a terminal angle of denominator s the two polynomials have just
two and three coefficients. Passing to W = Y^s makes the computation
independent of both degrees.
-/

@[expose] public section
noncomputable section
namespace J2.Poles.DoubleForm
open Polynomial

variable {K : Type*} [Field K] {s r : ℕ} {A B R : Polynomial K} {u L a b t G h v : K}

theorem shape (e : EndForm r s 2 s A B u L) (hs : 1 < s) (hr : s+1 = r*2) :
    A = X*(C (A.coeff 1)+C (u^r)*X^s) ∧
    B = C (B.coeff 0)+C (B.coeff s)*X^s+C (u^s)*X^(s*2) := by
  constructor
  · rw [show X*(C (A.coeff 1)+C (u^r)*X^s) =
        C (A.coeff 1)*X^1+C (u^r)*X^(s+1) by ring]
    ext j
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases hj : j = 1
    · rw [ite_eq_left hj,ite_eq_right (by omega),add_zero,hj]
    rw [ite_eq_right hj,zero_add,hr]
    split
    · rename_i he; rw [he,e.leadA]
    rename_i hne
    rcases le_or_gt j (r*2) with hj'|hj'
    · apply e.first _ hj'
      rintro ⟨k,hk⟩
      have hl : k < 2 := Nat.lt_of_mul_lt_mul_left (by omega : s*k < s*2)
      interval_cases k <;> norm_num at hk <;> omega
    · exact coeff_eq_zero_of_natDegree_lt (e.da.trans_lt hj')
  · ext j
    rw [coeff_add,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases hj : j = 0
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        add_zero,add_zero,hj]
    rw [ite_eq_right (by omega),zero_add]
    by_cases ht : j = s
    · rw [ite_eq_left ht,ite_eq_right (by omega),add_zero,ht]
    rw [ite_eq_right ht,zero_add]
    split
    · rename_i he; rw [he,e.leadB]
    rename_i hne
    rcases le_or_gt j (s*2) with hj'|hj'
    · apply e.second _ hj'
      rintro ⟨k,hk⟩
      have hl : k ≤ 2 := Nat.le_of_mul_le_mul_left (by omega : s*k ≤ s*2) (by omega)
      interval_cases k <;> norm_num at hk <;> omega
    · exact coeff_eq_zero_of_natDegree_lt (e.db.trans_lt hj')

theorem derivative_first (s : ℕ) (b a : K) :
    derivative (X*(C b+C a*X^s)) = C b+((s:Polynomial K)+1)*C a*X^s := by
  rw [derivative_mul,derivative_X,map_add,derivative_C,derivative_mul,derivative_C]
  have hs := scaled_derivative_pow (X:Polynomial K) s
  rw [derivative_X] at hs
  linear_combination C a*hs

theorem derivative_second (s : ℕ) (G t h : K) :
    X*derivative (C G+C t*X^s+C h*X^(s*2)) =
      (s:Polynomial K)*(C t*X^s+2*C h*X^(s*2)) := by
  rw [map_add,map_add,derivative_C,derivative_mul,derivative_mul,derivative_C,derivative_C]
  have h₁ := scaled_derivative_pow (X:Polynomial K) s
  have h₂ := scaled_derivative_pow (X:Polynomial K) (s*2)
  rw [derivative_X] at h₁ h₂
  push_cast at h₂
  linear_combination C t*h₁+C h*h₂

variable [CharZero K]

theorem equations (hs : 1 < s) (hr : s+1 = r*2)
    (ha : A = X*(C b+C a*X^s)) (hb : B = C G+C t*X^s+C h*X^(s*2))
    (he : r*A*derivative B-s*derivative A*B = C L) :
    -(s:K)*b*G = L ∧ ((r:K)-1)*b*t = 2*r*a*G ∧ (s:K)*b*h = r*a*t := by
  have eq : (r:Polynomial K)*(C b+C a*X)*((s:Polynomial K)*(C t*X+2*C h*X^2)) -
      (s:Polynomial K)*(C b+((s:Polynomial K)+1)*C a*X)*(C G+C t*X+C h*X^2) = C L := by
    apply expand_injective (show 0 < s by omega)
    simp only [map_mul,map_add,map_sub,map_pow,map_natCast,map_ofNat,map_one,expand_C,expand_X,
      ← pow_mul]
    rw [ha,hb,derivative_first] at he
    rw [← derivative_second s G t h]
    linear_combination he
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) eq
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) eq
  have h₂ := congrArg (fun p : Polynomial K => p.coeff 2) eq
  norm_num [coeff_product,coeff_sub,coeff_add,coeff_C,coeff_X,coeff_one,coeff_X_pow,Finset.sum_range_succ]
    at h₀ h₁ h₂
  have hn : (s:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsr : (s:K)+1 = r*2 := by exact_mod_cast hr
  refine ⟨by linear_combination h₀,?_,?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination h₁+(s:K)*a*G*hsr
  · apply mul_left_cancel₀ hn
    linear_combination h₂+((s:K)*b*h+(s:K)*a*t)*hsr

omit [CharZero K] in
theorem remainder (hs : 1 < s)
    (ha : A = X*(C b+C a*X^s)) (hb : B = C G+C t*X^s+C h*X^(s*2))
    (hd : A.natDegree = s+1) (hr : R.degree < ↑(s+1:ℕ))
    (hv : R.coeff s = v*a) (hq : A ∣ B-R) : a*t-b*h = v*a^2 := by
  let T := C (a*G) + C (a*t-b*h)*X^s
  have hx : C a*B - T = A*(X^(s-1)*C h) := by
    have he : (X:Polynomial K)^(s-1)*X = X^s := by rw [← pow_succ,Nat.sub_add_cancel hs.le]
    rw [ha,hb,mul_comm X,mul_assoc,← mul_assoc X,mul_comm X,he,pow_mul]
    simp only [T,map_mul,map_sub]
    ring
  have hh : A ∣ C a*R-T := by
    rw [show C a*R-T = C a*B-T-C a*(B-R) by ring,hx]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hq _)
  have hr' : R.natDegree ≤ s := by
    by_cases hz : R = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr hr)
  have hl : (C a*R).natDegree ≤ s :=
    natDegree_mul_le.trans (by rw [natDegree_C]; omega)
  have ht : T.natDegree ≤ s := natDegree_add_le _ _ |>.trans (max_le (by rw [natDegree_C]; omega)
    (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add])))
  have he : C a*R = T := by
    by_contra hn
    have := (natDegree_le_of_dvd hh (sub_ne_zero.mpr hn)).trans
      ((natDegree_sub_le _ _).trans (max_le hl ht))
    omega
  have hh' := congrArg (fun p : Polynomial K => p.coeff s) he
  simp only [coeff_C_mul,hv,T,coeff_add,coeff_C,coeff_X_pow,ite_true,ite_eq_right
    (show s ≠ 0 by omega),zero_add,mul_one] at hh'
  linear_combination -hh'

omit [CharZero K] in
theorem scalar {r s : K} (hr : r ≠ 0) (hs : s+1 = r*2)
    (ha : a ≠ 0) (hh : h ≠ 0) (hu : a^2 = h*u)
    (e₀ : -s*b*G = L) (e₁ : (r-1)*b*t = 2*r*a*G) (e₂ : s*b*h = r*a*t)
    (e₃ : a*t-b*h = v*a^2) :
    r*s^2*v^3*u^2 = -2*(r-1)^2*L := by
  have ht : (r-1)*t = s*v*a := by
    apply mul_left_cancel₀ ha
    linear_combination e₂ + s*e₃ - a*t*hs
  have hb : (r-1)*b = r*v*u := by
    apply mul_left_cancel₀ hh
    linear_combination e₂ + r*e₃ - b*h*hs + r*v*hu
  have hg : 2*r*G = s*b*v := by
    apply mul_left_cancel₀ ha
    linear_combination b*ht - e₁
  apply mul_left_cancel₀ hr
  linear_combination -2*r*(r-1)^2*e₀ - (r-1)^2*s*b*hg -
    s^2*v*((r-1)*b+r*v*u)*hb

theorem law (e : EndForm r s 2 s A B u L) (hs : 1 < s) (hr : s+1 = r*2)
    (hu : u ≠ 0) (hd : R.degree < ↑(r*2:ℕ)) (hv : R.coeff (r*2-1) = v*A.coeff (r*2))
    (hq : A ∣ B-R) : (r:K)*s^2*v^3*u^2 = -2*((r:K)-1)^2*L := by
  obtain ⟨ha,hb⟩ := shape e hs hr
  obtain ⟨e₀,e₁,e₂⟩ := equations hs hr ha hb e.eqn
  rw [e.leadA,← hr,Nat.add_sub_cancel] at hv
  rw [← hr] at hd
  have he := remainder hs ha hb (e.da.trans hr.symm) hd hv hq
  exact scalar (Nat.cast_ne_zero.mpr (by omega)) (by exact_mod_cast hr)
    (pow_ne_zero r hu) (pow_ne_zero s hu) (by rw [← pow_mul,← hr,pow_succ]) e₀ e₁ e₂ he

end J2.Poles.DoubleForm
