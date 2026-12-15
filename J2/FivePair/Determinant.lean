module

public import J2.FivePair.Fixed

/-! # The degree-thirty resonance of the third determinant -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD

variable {K : Type*} [Field K] {A B D N U V T R f g s l W : K[X]}
    {a b c d e J u v t k w : K} {m n p q r i : ℕ}


def wedge (A B U V : K[X]) := 5*B*U-4*A*V

theorem wedge_theta (he : 4*A*derivative B-5*derivative A*B = C J)
    (h : U*derivative B-5*derivative U*B+4*A*derivative V-2*derivative A*V = 0) :
    theta 3 2 A (wedge A B U V) = C (-3*J)*(X*U) := by
  rw [theta_eq]
  simp only [wedge,map_sub,derivative_mul,derivative_ofNat,map_mul,map_neg,map_ofNat]
  norm_num
  linear_combination 2*A*X*h-3*X*U*he

theorem wedge_degree [CharZero K] (ha : A.natDegree = 20) (hu : U.natDegree ≤ 21)
    (h : theta 3 2 A N = C (-3*J)*(X*U)) : N.natDegree ≤ 30 := by
  by_contra! hd
  have ht := (theta_degree (m := 3) (n := 2)
    (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree))
    (ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)) (by omega)).2
  have hl := (natDegree_C_mul_le (-3*J) (X*U)).trans natDegree_mul_le
  rw [← h,ht,natDegree_X] at hl
  omega

theorem wedge_small (hn : N.natDegree ≤ 30) (hv : X^2 ∣ N) :
    (reflect 30 N).natDegree ≤ 28 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_reflect]
  rcases le_or_gt i 30 with h|h
  · rw [revAt_le h]
    exact X_pow_dvd_iff.mp hv _ (by omega)
  rw [revAt_eq_self_of_lt h]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem wedge_reverse (ha : A.natDegree = 20) (hu : U.natDegree ≤ 21)
    (hn : N.natDegree ≤ 30) (h : theta 3 2 A N = C (-3*J)*(X*U)) :
    theta 3 2 (reflect 20 A) (reflect 30 N) =
      C (3*J)*(X^28*reflect 21 U) := by
  have he := reflect_theta ha.le hn (by decide : 3*20 = 2*30)
  rw [h,reflect_C_mul,show 20+30 = 29+21 from rfl,reflect_mul X U
    (by rw [natDegree_X]; decide : (X:K[X]).natDegree ≤ 29) hu] at he
  have hx : reflect 29 (X : K[X]) = X^28 := by
    simpa only [pow_one,revAt_le (by decide : 1 ≤ 29)] using (reflect_monomial (R := K) 29 1)
  rw [hx,neg_mul,map_neg,neg_mul,neg_inj] at he
  exact he.symm

theorem first_amplitude (ha : A.natDegree = 20) (hn : (wedge A B U V).natDegree ≤ 30)
    (h : Residue.Amplitude (A^2) (X*(A*V-U*B)) v) :
    Residue.Amplitude (A^2) (X*(B*U)) (4*v) := by
  have he : Residue.Amplitude (A^2) (X*wedge A B U V) 0 :=
    .small (by rw [natDegree_pow,ha]; have := natDegree_mul_le (p := X) (q := wedge A B U V)
               rw [natDegree_X] at this; omega)
  convert (h.scale 4).add he using 1
  · rw [map_ofNat,wedge]; ring
  · ring

theorem second_amplitude (ha : A.natDegree = 20) (hb : B.natDegree = 25)
    (hn : (wedge A B U V).natDegree ≤ 30)
    (h : Residue.Amplitude ((A^2)^2) (A^2*(B*V+V*B)-(A*U+U*A)*B^2) 0) :
    Residue.Amplitude (A^4) (A*B^2*U) 0 := by
  have he : Residue.Amplitude ((A^2)^2) (A*B*wedge A B U V) 0 :=
    .small (by
      rw [natDegree_pow,natDegree_pow,ha]
      refine Nat.add_le_add_right (natDegree_mul_le.trans
        (Nat.add_le_add natDegree_mul_le hn)) _ |>.trans ?_
      rw [ha,hb]; decide)
  convert (h.scale 2).add he using 1
  · ring
  · rw [map_ofNat,wedge]; ring
  · ring

end J2.FivePair
