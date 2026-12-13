module

public import J2.Eleven.Shift
public import J2.Light.Pair
public import J2.Light.Reflect

/-! # Pulling the light center through the translated angle -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R W : Plane K} {J β : K} {n γ i j : ℕ}
open Moment Residue Light
open MvPolynomial

variable {T I : Plane K} {u : Polynomial K}

theorem reverse_along (u : Polynomial K) :
    reindex (axis 1) 0 0 (along u) = vertical u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul along,map_pow along,along_X,along_C,
      show MvPolynomial.C c*x K^i = monomial (idx i 0) c by simp [monomial_pair],
      reindex_term,wt_axis,idx_left,idx_right]
    simp

theorem reversed_shift (u : Polynomial K) :
    reindex (axis 1) 1 0 (y K+along u) = 1+x K*vertical u := by
  rw [map_add,(along_bound u).reindex_raise (by decide : (0:ℤ) ≤ 1),reverse_along,
    show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term,wt_axis,idx_left,idx_right]
  simp

theorem reversed_term (u : Polynomial K) {e : Exponent}
    (he : e 1 ≤ n) (c : K) :
    reindex (axis 1) n 0 (translateY u (monomial e c)) =
      MvPolynomial.C c*(x K^(n-e 1)*(y K^e 0*(1+x K*vertical u)^e 1)) := by
  have hv := (bound_y K (axis 1)).add ((along_bound u).mono (by decide))
  rw [translateY,reindex_subst_term (v := axis 1) (bound_x K _) hv
    (by rw [wt_axis]; omega : wt (axis 1) e ≤ ↑n),wt_axis]
  have hx : reindex (axis 1) 0 0 (x K) = y K := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp
  rw [show axis 1 0 = 0 from rfl,show axis 1 1 = 1 from rfl,hx,reversed_shift,
    show ((n:ℤ)-e 1).toNat = n-e 1 by omega]

theorem apply_vertical (u : Polynomial K) (U V : Plane K) :
    subst U V (vertical u) = Polynomial.aeval V u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,vertical_C,vertical_X,
      map_mul,map_pow,subst_C,subst_y,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    rfl

theorem pull_term {a l : ℕ} (hi : i ≤ 3*n) (hj : 11*n ≤ 4*i+j) (c : K)
    (hh : Deep a l (1+x K*I*Polynomial.aeval T u - I*T^4)) :
    Deep a l (MvPolynomial.C c*((x K*I)^i*(T^(4*i+j-11*n)*
        (1+x K*I*Polynomial.aeval T u)^(3*n-i))) -
      I^(3*n)*T^n*(MvPolynomial.C c*(x K^i*T^j))) := by
  have he := sub_dvd_pow_sub_pow (1+x K*I*Polynomial.aeval T u) (I*T^4) (3*n-i)
  have h₁ : I^i*I^(3*n-i) = I^(3*n) := by rw [← pow_add,Nat.add_sub_of_le hi]
  have h₂ : T^(4*i+j-11*n)*(T^4)^(3*n-i) = T^n*T^j := by
    rw [← pow_mul,← pow_add,← pow_add,show 4*i+j-11*n+4*(3*n-i) = n+j by omega]
  apply hh.dvd
  have h₃ := dvd_mul_of_dvd_right he
    (MvPolynomial.C c*(x K*I)^i*T^(4*i+j-11*n))
  convert h₃ using 1
  rw [mul_sub]
  congr 1
  · ring
  rw [mul_pow,mul_pow,mul_assoc (I^(3*n)),← h₁,show T^n*(MvPolynomial.C c*(x K^i*T^j)) =
      MvPolynomial.C c*x K^i*(T^n*T^j) by ring,← h₂]
  ring

theorem Frame.pull {a l : ℕ} (h : Frame n P)
    (hv : Deep a l (subst (x K) T P))
    (hh : Deep a l (1+x K*I*Polynomial.aeval T u - I*T^4)) :
    Deep a l (subst (x K*I) T (reindex (axis 1) (↑(3*n:ℕ)) 0 (translateY u (angular n P)))) := by
  suffices hd : Deep a l (subst (x K*I) T
      (reindex (axis 1) (↑(3*n:ℕ)) 0 (translateY u (angular n P))) -
      I^(3*n)*T^n*subst (x K) T P) by
    simpa using hd.add (hv.dvd (dvd_mul_left _ (I^(3*n)*T^n)))
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply bound_sum
  intro d hd
  have h₁ := h.box.left _ hd
  have h₂ := h.box.right _ hd
  have h₃ := h.low _ hd
  rw [wt_axis] at h₁ h₂
  rw [wt_inward] at h₃
  have hi : d 0 ≤ 3*n := by omega
  have hl : 11*n ≤ 4*d 0+d 1 := by omega
  rw [angular_monomial _ _ _ hi (by omega),reversed_term u (by rw [idx_right]; omega),
    idx_left,idx_right,Nat.sub_sub_self hi,monomial_pair]
  simp only [map_mul,map_pow,map_add,map_one,subst_C,subst_x,subst_y,apply_vertical]
  exact pull_term hi hl _ hh

theorem Frame.probe {a l : ℕ} (h : Frame n P) (ha : 0 < a) (hl : 0 < l)
    (hv : Deep a l (subst (x K) T P)) (hz : (border T).eval 0 ≠ 0)
    (ht : (derivative (border T)).eval 0 ≠ 0) (u : Polynomial K) :
    ∃ v : Probe K, Deep a l (v.app (reindex (axis 1) (↑(3*n:ℕ)) 0
      (translateY u (angular n P)))) := by
  let W := T^4-x K*Polynomial.aeval T u
  have hw : (border W).eval 0 ≠ 0 := by simp [W,hz]
  obtain ⟨I,hi⟩ := inverse_to ha hw rfl l
  have hu : (border I).eval 0 ≠ 0 := by
    intro hI
    have hh := hi.coeff (i := 0) (by omega)
    simp [coeff_zero_eq_eval_zero,hI] at hh
  refine ⟨⟨I,T,hu,ht⟩,h.pull hv ?_⟩
  show Deep a l (1+x K*I*Polynomial.aeval T u-I*T^4)
  rwa [show 1+x K*I*Polynomial.aeval T u-I*T^4 = 1-W*I by dsimp [W]; ring]

end J2.Eleven
