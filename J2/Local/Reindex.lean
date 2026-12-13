module

public import J2.Profile
public import J2.Crossing.Primitive

/-!
# Finite local changes of weight

A term of weight a and retained exponent j becomes X^(R-a) Y^j.
Every use of the multiplication and differentiation laws has an explicit
upper bound, so that all exponents stay nonnegative.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {R S : ℤ} {i : Fin 2}

def reindex (w : Weight) (R : ℤ) (i : Fin 2) : Plane K →ₗ[K] Plane K :=
  (Finsupp.lsum K (fun m : Exponent =>
    monomial (idx (R - wt w m).toNat (m i)))).comp
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem reindex_monomial (w : Weight) (R : ℤ) (i : Fin 2) (m : Exponent) (c : K) :
    reindex w R i (monomial m c) = monomial (idx (R - wt w m).toNat (m i)) c := by
  unfold reindex
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,AddMonoidAlgebra.coeffLinearEquiv_apply]
  change (Finsupp.lsum K _) (Finsupp.single m c) = _
  rw [Finsupp.lsum_single]

theorem reindex_term (w : Weight) (R : ℤ) (i : Fin 2) (m : Exponent) (c : K) :
    reindex w R i (monomial m c) = C c * (x K ^ (R - wt w m).toNat * y K ^ m i) := by
  rw [reindex_monomial,monomial_pair,idx_left,idx_right]

theorem reindex_C (w : Weight) (R : ℤ) (i : Fin 2) (c : K) :
    reindex w R i (C c) = C c * x K ^ R.toNat := by
  rw [show (C c : Plane K) = monomial 0 c from rfl,reindex_term]
  simp

theorem reindex_C_mul (w : Weight) (R : ℤ) (i : Fin 2) (c : K) (P : Plane K) :
    reindex w R i (C c * P) = C c * reindex w R i P := by
  rw [C_mul',map_smul,C_mul']

theorem reindex_int_mul (w : Weight) (R : ℤ) (i : Fin 2) (c : ℤ) (P : Plane K) :
    reindex w R i ((c:Plane K) * P) = (c:Plane K) * reindex w R i P := by
  rw [← map_intCast (C : K →+* Plane K),reindex_C_mul]

theorem Bound.reindex_mul (hp : Bound w P R) (hq : Bound w Q S) (i : Fin 2) :
    reindex w (R+S) i (P*Q) = reindex w R i P * reindex w S i Q := by
  rw [P.as_sum,Q.as_sum,Finset.sum_mul,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h₁ := hp m hm
  have h₂ := hq n hn
  rw [monomial_mul_monomial,reindex_term,reindex_term,reindex_term,map_add,Finsupp.add_apply,
    show (R+S-(wt w m+wt w n)).toNat = (R-wt w m).toNat + (S-wt w n).toNat by omega,
    pow_add,pow_add,map_mul]
  ring

theorem reindex_partial (w : Weight) (R : ℤ) (i : Fin 2) (P : Plane K) :
    pderiv 1 (reindex w R i P) = reindex w (R-w i) i (pderiv i P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [reindex_monomial,pderiv_monomial,pderiv_monomial,reindex_monomial,idx_right]
  by_cases hz : m i = 0
  · simp [hz]
  have hle := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
  have he : wt w (m-Finsupp.single i 1) + w i = wt w m := by
    rw [← wt_single w i,← map_add,tsub_add_cancel_of_le hle]
  congr 2
  apply exp_ext
  · rw [Finsupp.tsub_apply,idx_left,idx_left,Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1)]
    omega
  · simp

end J2
