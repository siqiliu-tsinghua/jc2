module

public import J2.Residue.Finite
public import J2.Coefficients.Scale

/-!
# Polynomiality in a column chart

Move the selected root back and substitute X^u Y. At a point away
from the origin the extra powers of X do not affect any order.
-/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q R U V : Plane K} {m u E F : ℕ}
  {A : Polynomial K} {z J : K}

theorem subst_along (W : Plane K) (A : Polynomial K) :
    subst (x K) W (along A) = along A := by
  induction A using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

namespace Residue

theorem Fraction.move (h : Fraction P Q m A R) (G : Polynomial K) :
    Fraction (subst (x K) (moveY G) P) (subst (x K) (moveY G) Q) m A
      (subst (x K) (moveY G) R) := by
  obtain ⟨L,hL⟩ := h.data
  refine ⟨h.low.subst (bound_x _ _) (bound_moveY _),subst (x K) (moveY G) L,?_⟩
  rw [← subst_along (moveY G) A,← map_mul,hL,map_add,map_mul]

theorem Fraction.scale (h : Fraction P Q m A R)
    (hp : scaleY (Polynomial.X^u) P = x K^E*U)
    (hq : scaleY (Polynomial.X^u) Q = x K^F*V) :
    Fraction U V m (A*Polynomial.X^F) (scaleY (Polynomial.X^u) R) := by
  obtain ⟨L,hL⟩ := h.data
  refine ⟨?_,x K^E*scaleY (Polynomial.X^u) L,?_⟩
  · rw [low_iff]
    intro j hj
    rw [slice_scaleY,low_iff.mp h.low _ hj,mul_zero]
  have he := congrArg (scaleY (Polynomial.X^u)) hL
  rw [map_mul,map_add,map_mul,scaleY_along,hp,hq] at he
  rw [map_mul,map_pow,along_X]
  linear_combination he

open Polynomial
theorem X_order (ha : A ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    (X^n*A).rootMultiplicity z = A.rootMultiplicity z := by
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n X_ne_zero) ha),
    rootMultiplicity_eq_zero (by simp [IsRoot,hz]),zero_add]

theorem Fraction.regular [CharZero K] [IsAlgClosed K] (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ha : (slice P m).eval 0 ≠ 0) (hd : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hA : A.eval 0 ≠ 0) (G : Polynomial K)
    (hU : scaleY (X^u) (subst (x K) (moveY G) P) = x K^E*U)
    (hV : scaleY (X^u) (subst (x K) (moveY G) Q) = x K^F*V)
    (hj : jac U V = MvPolynomial.C J) :
    A*slice P m ∣ slice R (m-1) := by
  classical
  by_cases hr : slice R (m-1) = 0
  · rw [hr]; exact dvd_zero _
  have hn : slice P m ≠ 0 := fun he => ha (by rw [he,eval_zero])
  have hAn : A ≠ 0 := fun he => hA (by rw [he,eval_zero])
  have h' := (h.move G).scale hU hV
  have hv : Bound (axis 1) U m := by
    apply horizontal_bound
    intro j hj
    have he := congrArg (fun P => slice P j) hU
    rw [slice_scaleY,slice_x_pow_mul,(hp.subst (bound_x _ _) (bound_moveY G)).slice_zero hj,
      mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ X_ne_zero)
  have he := congrArg (fun P => slice P m) hU
  rw [slice_scaleY,hp.slice_moveY,slice_x_pow_mul,← pow_mul] at he
  have ht : slice U m ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero] at he
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hn he
  have hR : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact h.low
  have hl : slice (scaleY (X^u) (subst (x K) (moveY G) R)) (m-1) = X^(u*(m-1))*slice R (m-1) :=
    by rw [slice_scaleY,hR.slice_moveY,← pow_mul]
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (mul_ne_zero hAn hn)
  apply Multiset.le_iff_count.mpr
  intro z
  rw [count_roots,count_roots,rootMultiplicity_mul (mul_ne_zero hAn hn)]
  by_cases hz : z = 0
  · rw [hz,rootMultiplicity_eq_zero (show ¬ A.IsRoot 0 from hA),
      rootMultiplicity_eq_zero (show ¬ (slice P m).IsRoot 0 from ha)]
    exact Nat.zero_le _
  have hz' := congrArg (rootMultiplicity z) he
  rw [X_order hn hz,X_order ht hz] at hz'
  have hd' : (slice U m).rootMultiplicity z < m :=
    hz' ▸ hd z hz
  have hb := h'.finite hv hj ht
    (by rw [hl]; exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hr) hd'
  rw [hl,mul_comm A,X_order hAn hz,X_order hr hz,← hz'] at hb
  exact hb

end Residue
end J2
