module

public import J2.TwinFour.Descent
public import J2.TwoRoots.Bracket

/-! # The odd first coefficient in the conjugate quadruple chart -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

theorem next_coeff (hp : Bound (inward 3 2) P (-((3:ℤ)*(m+1)))) :
    (coeffX (focus 3 2 (m+1) P) 1).coeff m = entry P 2 m := by
  have hz : zoom 3 2 P = x K^(3*(m+1))*focus 3 2 (m+1) P := by
    simpa only [focus,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
      zoom_eq (a := 3) (b := 2) (m := 3*(m+1)) (P := P) (by push_cast; exact hp)
  rw [coeffX_coeff,← entry_zoom 3 (by decide : 0 < 2) P 2 m,hz,
    show 2*2+3*m = 1+3*(m+1) by omega,entry_pad]

theorem next_degree (hp : Bound (inward 3 2) P (-((3:ℤ)*(m+1)))) :
    (coeffX (focus 3 2 (m+1) P) 1).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeffX_coeff]
  by_contra he
  obtain ⟨u,hu,h⟩ := reindex_hit (P := P) (MvPolynomial.mem_support_iff.mpr he)
  have hi := hp u hu
  rw [wt_inward] at hi
  simp only [idx_eq_iff,wt_inward] at h
  omega

theorem next_near (P : Plane K) (a t : K) :
    coeffX (Parabolic.near a t P) 1 =
    (coeffX P 1+C t*derivative (border P)).comp (X+C a) := by
  rw [← border_dx,Parabolic.near,pderiv_subst]
  have hx : MvPolynomial.pderiv 0 (x K) = 1 := by simp [x]
  have hy : MvPolynomial.pderiv 0 (y K+MvPolynomial.C a+MvPolynomial.C t*x K) = MvPolynomial.C t := by simp [x,y]
  rw [hx,hy,mul_one,map_add,map_mul,border_subst,border_subst,border_dx,border_dy,add_comp,mul_comp,C_comp]
  simp [mul_comm]

theorem next_dvd (h : Parabolic.Close P 2 a t) :
    (X-C a)^8 ∣ coeffX P 1+C t*derivative (border P) := by
  rw [X_sub_C_pow_dvd_iff,← next_near,X_pow_dvd_iff]
  intro n hn
  rw [coeffX_coeff]
  by_contra he
  have hd := h.low _ (MvPolynomial.mem_support_iff.mpr he)
  rw [wt_inward,idx_left,idx_right] at hd
  omega

theorem next_odd (h : Congruent P 2 18) :
    (coeffX P 1).comp (-X) = -coeffX P 1 := by
  rw [as_sum_range_C_mul_X_pow (coeffX P 1),sum_comp,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comp,C_comp,pow_comp,X_comp]
  by_cases he : (coeffX P 1).coeff i = 0
  · simp [he]
  rw [coeffX_coeff] at he
  have hi := h _ (MvPolynomial.mem_support_iff.mpr he)
  rw [idx_left,idx_right,Nat.ModEq] at hi
  have ho : Odd i := ⟨i/2,by omega⟩
  rw [ho.neg_pow,mul_neg]

theorem tight (hf : f.Monic) (hd : f.natDegree = m) (hg : g.natDegree ≤ m)
    (he : f ∣ g) : g = C (g.coeff m)*f := by
  obtain ⟨q,rfl⟩ := he
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_mul hf.ne_zero hq,hd] at hg
  rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega),mul_comm f,coeff_C_mul,
    ← hd,coeff_natDegree,hf.leadingCoeff,mul_one]

theorem odd_split [CharZero K] (ha : a ≠ 0) (hd : f.natDegree ≤ 17)
    (ho : f.comp (-X) = -f) (he : (X-C a)^8 ∣ f) :
    f = C (f.coeff 17)*(X*(X^2-C (a^2))^8) := by
  have hn : (X+C a)^8 ∣ f := by
    have ht := (dvd_comp_neg_X_iff ((X-C a)^8) f).mp (by rw [ho];exact dvd_neg.mpr he)
    rwa [pow_comp,sub_comp,X_comp,C_comp,← neg_add',Even.neg_pow (by decide : Even 8)] at ht
  have hc : IsCoprime (X-C a) (X+C a) :=
    coprime_linear (by simp [← two_mul,ha])
  have hv := hc.pow.mul_dvd he hn
  rw [← mul_pow,show (X-C a)*(X+C a) = X^2-C (a^2) by rw [map_pow];ring] at hv
  have hm : IsCoprime (X : K[X]) ((X^2-C (a^2))^8) := by
    simpa only [show X-C (0:K) = X by rw [map_zero,sub_zero]] using (coprime_linear (z := (0:K)) (v := (X^2-C (a^2))^8) (by simp [ha]))
  have hx : X ∣ f := by
    have h₁ := congrArg (eval (0:K)) ho
    simp [eval_comp] at h₁
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact (mul_eq_zero.mp (show 2*f.eval 0 = 0 by rw [two_mul];linear_combination h₁)).resolve_left
      (by norm_num)
  have hm' := (monic_X_pow_sub_C (a^2) (by decide : (2:ℕ) ≠ 0)).pow 8
  exact tight (monic_X.mul hm') (by rw [monic_X.natDegree_mul hm',natDegree_pow,
    natDegree_X_pow_sub_C,natDegree_X]) hd (hm.mul_dvd hx hv)

/-- Twice the infinitesimal correction of the degree-nine column. -/
def tangent (a t u : K) : K[X] :=
  C u*(X^2-C (a^2))^4-C (16*a^2*t)*(X^2-C (a^2))^3

theorem parent_derivative (a : K) :
    derivative (parent a) = 9*(X^2-C (a^2))^4+8*C (a^2)*(X^2-C (a^2))^3 := by
  norm_num [parent,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem first_tangent [CharZero K] (ha : a ≠ 0) (h : Parabolic.Close P 2 a t)
    (hp : border P = C v*parent a^2) (hd : (coeffX P 1).natDegree ≤ 17)
    (he : (coeffX P 1).coeff 17 = v*u) :
    coeffX P 1 = C v*parent a*tangent a t u := by
  have hr : (parent a^2).natDegree = 18 := by rw [natDegree_pow,(parent_degree a).2]
  have hi : (border P).natDegree ≤ 18 := by rw [hp,← hr];exact natDegree_C_mul_le _ _
  have hv : (border P).coeff 18 = v := by
    rw [hp,coeff_C_mul,← hr,coeff_natDegree,((parent_degree a).1.pow 2).leadingCoeff,mul_one]
  have ho : (derivative (border P)).comp (-X) = -derivative (border P) := by
    rw [hp,derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow,parent_derivative]
    norm_num [parent,mul_comp,pow_comp,sub_comp,add_comp]
  have hs := odd_split ha
    (natDegree_add_le_of_degree_le (p := coeffX P 1) (q := C t*derivative (border P))
      hd ((natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by omega))))
    (by rw [add_comp,next_odd h.parity,mul_comp,C_comp,ho,mul_neg,neg_add]) (next_dvd h)
  rw [coeff_add,he,coeff_C_mul,coeff_derivative,show 17+1 = 18 by decide,hv,hp,derivative_mul,
    derivative_C,zero_mul,zero_add,derivative_pow,parent_derivative] at hs
  norm_num [parent,tangent,map_ofNat] at hs ⊢
  linear_combination hs

end J2.TwinFour
