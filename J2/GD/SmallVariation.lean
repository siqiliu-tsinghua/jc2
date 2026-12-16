module

public import J2.GD.Positive.Theta
public import J2.TwoRoots.Bracket

/-! # Small variations of a constant-source face at a nonresonant degree -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B p q : K[X]} {r s i m : ℕ} {L : K}

/-- At a constant-source face a small variation can be nonzero only
    if the leading degrees resonate. No bound on the second row is needed. -/
theorem small_variation (hr : 0 < r) (hm : 0 < m) (he : r+s = m+i)
    (hj : L ≠ 0) (hL : r*A*derivative B-s*derivative A*B = C L)
    (h : ((r:K[X])-i)*p*derivative B-s*derivative p*B +
      r*A*derivative q-((s:K[X])-i)*derivative A*q = 0)
    (hp : 1+p.natDegree < A.natDegree) (hn : ¬r ∣ m*A.natDegree) :
    p = 0 ∧ q = 0 := by
  let W := s*B*p-r*A*q
  have he' : (r:K[X])+s = m+i := by exact_mod_cast he
  have ht : theta m r A W = C (-(m:K)*L)*(X*p) := by
    rw [theta_eq,map_mul,map_neg,map_natCast]
    unfold W
    simp only [derivative_sub,derivative_mul,derivative_natCast]
    linear_combination (r:K[X])*A*X*h - (m:K[X])*X*p*hL +
      (r:K[X])*A*X*(derivative A*q-p*derivative B)*he'
  have ha := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hw : W = 0 := by
    by_contra hw
    have hh := (theta_degree (m := m) (n := r) ha hw
      (fun hh => hn ⟨_,hh⟩)).2
    have hd : (theta m r A W).natDegree < A.natDegree := by
      rw [ht]
      exact (natDegree_C_mul_le ..).trans_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X]; exact hp))
    omega
  rw [hw,theta_eq] at ht
  have hv : C (-(m:K)*L) ≠ 0 :=
    C_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')) hj)
  have hu : p = 0 := by
    apply (mul_eq_zero.mp ((mul_eq_zero.mp (show C (-(m:K)*L)*(X*p) = 0 by
      rw [← ht]; simp)).resolve_left hv)).resolve_left X_ne_zero
  refine ⟨hu,?_⟩
  unfold W at hw
  rw [hu,mul_zero,zero_sub,neg_eq_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') ha)

/-- Apply the degree criterion to either of the first two odd rows. -/
theorem small_odd {P Q : Plane K} (hr : 0 < r) (hm : 0 < m) (he : r+s = m+i)
    (hj : L ≠ 0) (hL : localJac r s P Q = MvPolynomial.C L)
    (hi : i = 1 ∨ i = 3 ∧ coeffX P 1 = 0 ∧ coeffX Q 1 = 0)
    (hp : 1+(coeffX P i).natDegree < (border P).natDegree)
    (hn : ¬r ∣ m*(border P).natDegree) :
    coeffX P i = 0 ∧ coeffX Q i = 0 := by
  have h₀ : r*border P*derivative (border Q)-s*derivative (border P)*border Q = C L := by
    have hh := congrArg border hL
    rw [border_localJac,border_C,Int.cast_natCast,Int.cast_natCast] at hh
    linear_combination hh
  refine small_variation hr hm he hj h₀ ?_ hp hn
  have hh := congrArg (fun Z => coeffX Z i) hL
  rw [show MvPolynomial.C L = x K^0*vertical (C L) by simp,coeffX_x_vertical] at hh
  rcases hi with rfl|⟨rfl,hp,hq⟩
  all_goals
    simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      coeffX_dy,coeffX_radial] at hh
  · norm_num at hh ⊢
    linear_combination hh
  norm_num [hp,hq] at hh ⊢
  linear_combination hh

end J2.GD
