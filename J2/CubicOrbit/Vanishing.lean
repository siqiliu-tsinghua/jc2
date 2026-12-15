module

public import J2.OuterFour.Contacts

/-! # Vanishing of the quadratic correction by its degree and its order at one -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

variable {K : Type*} [Field K] {H f v V M N : K[X]} {r a b c d w x : K}

theorem leading_square (p : K[X]) (n : ℕ) :
    (atRoot 1 (expand K 2 ((X-1)^n*p))).coeff n = 2^n*p.eval 1 := by
  rw [atRoot,expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,mul_comp,pow_comp,sub_comp,
    X_comp,one_comp,show ((X+C 1)^2-1:K[X]) = X*(X+2) by rw [map_one]; ring,
    mul_pow,mul_assoc]
  conv_lhs => arg 2; rw [← Nat.zero_add n]
  rw [coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_mul,eval_pow,eval_add,eval_X,eval_ofNat,
    zero_add,eval_comp,eval_pow,eval_add,eval_X,eval_C,zero_add,one_pow]

theorem base_nonzero (ht : top 1 ((X-1)^4*H) 0 ≠ 0) : H.eval 1 ≠ 0 := by
  have he : top 1 ((X-1)^4*H) 0 = 2^12*(H^3).eval 1 := by
    change (atRoot 1 ((expand K 2 ((X-1)^4*H))^3)).coeff 12 = _
    rw [← map_pow,mul_pow,← pow_mul]
    exact leading_square _ _
  rw [he,eval_pow] at ht
  exact fun h => ht (by rw [h]; ring)

theorem small_cast [CharP K 61] {i : ℕ} (hi : 0 < i) (hl : i < 61) : (i:K) ≠ 0 :=
  fun h => (Nat.not_dvd_of_pos_of_lt hi hl) ((CharP.cast_eq_zero_iff K 61 _).mp h)

theorem correction_zero [CharP K 61] (hh : H.natDegree = 3) (hf : f = (X-1)^4*H)
    (hv : v = (X-1)^2*H*V) (ht : top 1 f 0 ≠ 0)
    (hg : (Physical.dispersion 0 f 0 v).natDegree ≤ 8)
    (hs : Second (top 1 f) (lin 1 f 0) (quad 1 f 0 v) r a 0 c 0 0 w) : V = 0 := by
  have h₂ : (2:K) ≠ 0 := by simpa using small_cast (K := K) (i := 2) (by decide) (by decide)
  have h₃ : (3:K) ≠ 0 := by simpa using small_cast (K := K) (i := 3) (by decide) (by decide)
  have h₄ : (4:K[X]) ≠ 0 := by
    rw [← map_ofNat (C : K →+* K[X]) 4]
    exact C_ne_zero.mpr (by simpa using small_cast (K := K) (i := 4) (by decide) (by decide))
  have h₀ : quad 1 f 0 v 0 = 0 := by simpa using hs.zero
  have h₁ : quad 1 f 0 v 1 = 0 := by simpa [h₀] using hs.one
  have h₂' : quad 1 f 0 v 2 = 0 :=
    (mul_eq_zero.mp (hs.two.trans (by rw [h₀,h₁]; ring))).resolve_left h₂
  have hq (i : ℕ) (hi : i ≤ 2) : quad 1 f 0 v i = 0 := by
    interval_cases i <;> assumption
  subst f v
  by_contra hn
  have hH := base_nonzero ht
  have hne : H ≠ 0 := fun h => hH (by simp [h])
  have hy : (X-1:K[X]) ≠ 0 := by simpa using (X_sub_C_ne_zero (1:K))
  have hdy : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
  have hd : V.natDegree ≤ 2 := by
    rw [Physical.dispersion,map_zero] at hg
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero,add_zero] at hg
    rw [← mul_assoc,← mul_assoc,natDegree_mul
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h₄ X_ne_zero) (pow_ne_zero _ hy)) hne) hn,
      natDegree_mul (mul_ne_zero (mul_ne_zero h₄ X_ne_zero) (pow_ne_zero _ hy)) hne,
      natDegree_mul (mul_ne_zero h₄ X_ne_zero) (pow_ne_zero _ hy),
      natDegree_mul h₄ X_ne_zero,natDegree_ofNat,natDegree_X,natDegree_pow,hdy,hh] at hg
    omega
  let i := V.rootMultiplicity 1
  have hi : i ≤ 2 := (order_le_degree V 1).trans hd
  obtain ⟨W,hw,hw'⟩ := V.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 1
  have he : W.eval 1 ≠ 0 := fun he => hw' (dvd_iff_isRoot.mpr he)
  have hz := hq i hi
  have hu : OuterFour.row ((X-1)^4*H) 0 ((X-1)^2*H*V) 0 2 =
      expand K 2 ((X-1)^(6+i)*(3*H^2*W)) := by
    rw [map_one] at hw
    change V = (X-1)^i*W at hw
    rw [OuterFour.row,hw]
    simp only [map_zero,map_mul,map_pow,map_ofNat,pow_add]
    ring
  rw [quad,OuterFour.read,hu,show Variation.baseDegree 2 = 6 by decide,leading_square,eval_mul,
    eval_mul,eval_ofNat,eval_pow] at hz
  exact mul_ne_zero (pow_ne_zero _ h₂)
    (mul_ne_zero (mul_ne_zero h₃ (pow_ne_zero 2 hH)) he) hz

theorem first_coeff (f p : K[X]) (i : ℕ) (h : ∀ j < i, p.coeff j = 0) :
    (f*p).coeff i = f.coeff 0*p.coeff i := by
  rw [coeff_product,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_zero]
  intro j hj hn
  rw [Finset.mem_range] at hj
  rw [h _ (by omega),mul_zero]

theorem primitive_zero [CharP K 61] (hf : f.coeff 0 ≠ 0) (hm : M.natDegree ≤ 24)
    (h : Two f 0 0 M) : M = 0 := by
  by_contra hn
  let i := M.natTrailingDegree
  have hi : i ≤ 24 := (natTrailingDegree_le_natDegree M).trans hm
  have hn' : M.coeff i ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hn
  have hu (j : ℕ) (hj : j < i) : M.coeff j = 0 := coeff_eq_zero_of_lt_natTrailingDegree hj
  have hs (j : ℕ) : (M+2*X*derivative M).coeff j = M.coeff j*(1+2*(j:K)) := by
    rw [coeff_add,mul_assoc,coeff_ofNat_mul]
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]; ring
  have he : f*(M+2*X*derivative M) = 7*X*derivative f*M :=
    sub_eq_zero.mp (h.trans (by ring))
  have hv := congrArg (fun p : K[X] => p.coeff i) he
  rw [first_coeff _ _ i (fun j hj => by rw [hs,hu j hj,zero_mul]),
    first_coeff _ _ i hu,hs,mul_assoc 7,coeff_ofNat_mul,coeff_X_mul_zero,
    mul_zero,zero_mul] at hv
  have hq : (1:K)+2*(i:K) ≠ 0 := by
    simpa using small_cast (K := K) (i := 1+2*i) (by omega) (by omega)
  exact mul_ne_zero hf (mul_ne_zero hn' hq) hv

end J2.CubicOrbit
