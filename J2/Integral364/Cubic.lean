module

public import J2.GD.Positive.Theta
public import J2.Poles.EndForm

/-! # The polynomial quotient of the degree twelve angle by the degree nine angle -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S L D M N W : K[X]} {a b c d k l z u v w t J m n r : K} {i j : ℕ}
open GD

def eqn (T L M : K[X]) :=
  36*L^2*derivative T - 12*T*derivative L*L +
  3*(T^3+L)*derivative M-4*(3*T^2*derivative T+derivative L)*M

theorem term_bound (h : 3*A*derivative B-4*derivative A*B = C J)
    (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hd : W.natDegree ≤ 7) (he : B = T*A+W) :
    T.natDegree = 3 ∧ (theta 3 1 T A).natDegree ≤ 7 := by
  have ht : (T*A).natDegree = 12 := by
    rw [show T*A = B-W by rw [he,add_sub_cancel_right],
      natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
  have ha' := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have ht' : T ≠ 0 := by intro hh; rw [hh,zero_mul,natDegree_zero] at ht; contradiction
  rw [natDegree_mul ht' ha'] at ht
  refine ⟨by omega,?_⟩
  have hx : A*theta 3 1 T A =
      X*(C J-3*A*derivative W+4*derivative A*W) := by
    rw [he,derivative_add,derivative_mul] at h
    norm_num [theta_eq]
    linear_combination X*h
  by_cases hn : theta 3 1 T A = 0
  · simp [hn]
  have hw : (A*theta 3 1 T A).natDegree ≤ 16 := by
    rw [hx]
    have h₁ : (derivative W).natDegree ≤ 6 := by rw [natDegree_derivative]; omega
    have h₂ : (derivative A).natDegree ≤ 8 := by rw [natDegree_derivative]; omega
    compute_degree!; omega
  rw [natDegree_mul ha' hn] at hw
  omega

theorem cubic_bound (ha : A.Monic) (ht : T.Monic)
    (hd : A.natDegree = 9) (he : T.natDegree = 3)
    (hw : (theta 3 1 T A).natDegree ≤ 7) : (A-T^3).natDegree ≤ 4 := by
  have hm : (T^3).natDegree = 9 := by rw [natDegree_pow,he]
  have hg : (A-T^3).natDegree < 9 := degree_drop
    ((natDegree_sub_le ..).trans (by rw [hd,hm]; simp))
    (by rw [coeff_sub,← hd,coeff_natDegree,ha.leadingCoeff,hd,← hm,coeff_natDegree,
      (ht.pow 3).leadingCoeff,sub_self]) (by decide)
  by_contra! h
  have hh : theta 3 1 T (A-T^3) = theta 3 1 T A := by
    rw [theta_sub,show theta 3 1 T (T^3) = 0 by norm_num [theta_eq,derivative_pow,map_ofNat]; ring,sub_zero]
  rw [← hh,(theta_degree ht.ne_zero (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega)).2] at hw
  omega

theorem second_bound (h : 3*(T^3+L)*derivative B-4*derivative (T^3+L)*B = C J)
    (he : T.natDegree = 3) (hd : L.natDegree ≤ 4)
    (ha : (T^3+L).natDegree = 9) (hb : B.natDegree = 12) (hm : B.Monic) (ht : T.Monic) :
    ∃ M, M.natDegree ≤ 2 ∧ eqn T L M = C (9*J) := by
  let M := 9*B-9*T^4-12*T*L
  have hj : eqn T L M = C (9*J) := by
    unfold eqn M
    norm_num [derivative_add,derivative_sub,derivative_mul,derivative_pow,map_mul,map_ofNat] at h ⊢
    linear_combination 9*h
  refine ⟨M,?_,hj⟩
  have hv : (T^4).natDegree = 12 := by rw [natDegree_pow,he]
  have hw : (B-T^4).natDegree < 12 := degree_drop
    ((natDegree_sub_le ..).trans (by rw [hb,hv]; simp))
    (by rw [coeff_sub,← hb,coeff_natDegree,hm.leadingCoeff,hb,← hv,coeff_natDegree,
      (ht.pow 4).leadingCoeff,sub_self]) (by decide)
  have hg : M.natDegree ≤ 11 := by
    rw [show M = 9*(B-T^4)-12*T*L by unfold M; ring]
    apply (natDegree_sub_le ..).trans
    exact max_le (by rw [← map_ofNat C (n := 9)]; exact (natDegree_C_mul_le ..).trans (by omega)) (by compute_degree!; omega)
  by_contra! hn
  have hx : theta 4 3 (T^3+L) M =
      X*(36*L^2*derivative T-12*T*derivative L*L-C (9*J)) := by
    unfold eqn at hj
    rw [map_mul,map_ofNat] at hj
    norm_num [theta_eq,derivative_pow,derivative_add,map_ofNat]
    linear_combination -hj
  have hi : (theta 4 3 (T^3+L) M).natDegree ≤ 11 := by
    rw [hx]
    have h₁ : (derivative T).natDegree ≤ 2 := by rw [natDegree_derivative]; omega
    have h₂ : (derivative L).natDegree ≤ 3 := by rw [natDegree_derivative]; omega
    compute_degree!; omega
  rw [(theta_degree (m := 4) (n := 3) (f := T^3+L) (g := M) (ne_zero_of_natDegree_gt (n := 0) (by omega))
    (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega)).2] at hi
  omega

end J2.Integral364
