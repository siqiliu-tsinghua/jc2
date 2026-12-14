module

public import J2.Approx.Lift

/-! # Orders at two points for a power with an auxiliary factor -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

open Residue
variable {K : Type*} [Field K] {P Q U V W : Plane K} {z : K} {g : Polynomial K}
    {r s c k e q n i j : ℕ}

theorem Starts.pow (h : Starts P k) (n : ℕ) : Starts (P^n) (n*k) :=
  ⟨by rw [map_pow]; exact pow_ne_zero _ h.ne,
    by rw [map_pow,trailing_pow _ h.ne,h.ord]⟩

theorem PowerRow.with_factor (h : PowerRow e (W*P^n) q g)
    (path : Shifts r s c k P Q U V) :
    ∃ T : Plane K, border T = border W ∧ PowerRow e (T*U^n) q g := by
  induction path with
  | refl => exact ⟨W,rfl,h⟩
  | @push _ _ _ a b _ t _ _ _ ih =>
    obtain ⟨T,ht,hh⟩ := ih
    refine ⟨subst (x K) (shiftY a b) T,(border_shear _ t.ap b).trans ht,?_⟩
    rw [← map_pow,← map_mul]
    exact hh.shift t.ap b

theorem PowerRow.unit_order_before {L : ℕ} [CharZero K] [IsAlgClosed K] (h : PowerRow e (W*P^n) q g)
    (path : Shifts r s c k (center z P) Q U V) (hw : (border W).eval z ≠ 0)
    (he : 1 < e) (hn : 0 < n) (hp : Starts U e)
    (hb : Bound (inward L e) U (-((L:ℤ)*e))) (hq : e*q < L*(n+1)) :
    (e-1)*n ≤ g.rootMultiplicity z := by
  have hr := h.at_center z
  rw [map_mul,map_pow] at hr
  obtain ⟨T,ht,hr'⟩ := hr.with_factor path
  have ht' : (border T).eval 0 ≠ 0 := by
    rw [ht,border_center,Polynomial.eval_comp]; simpa
  have hu : Starts T 0 := ⟨fun h => ht' (by rw [h,Polynomial.eval_zero]),
    by rw [← row_order_zero,Polynomial.rootMultiplicity_eq_zero ht']⟩
  have hs : Starts (T*U^n) (e*n) := by simpa only [zero_add,mul_comm n e] using hu.mul (hp.pow n)
  have hh : Bound (inward ((↑L):ℤ) e) (T*U^n) (-(↑L*↑(e*n:ℕ))) := by
    have ht₀ : Bound (inward L e) T 0 := by
      intro m _
      rw [wt_inward,neg_nonpos]
      positivity
    push_cast
    convert ht₀.mul (hb.pow n) using 1
    ring
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  rcases hr'.initial_order (a := L) he hn hs hh (by omega) with ht|ht
  · exact ht
  have lt := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt ht
    ((Nat.add_lt_add_right hq _).trans_eq (Nat.mul_add _ _ _).symm))
  rw [Nat.sub_mul,one_mul]
  omega

theorem PowerRow.unit_order [CharZero K] [IsAlgClosed K] (h : PowerRow e (W*P^n) q g)
    (path : Shifts r s c k (center z P) Q U V) (hw : (border W).eval z ≠ 0)
    (he : 1 < e) (hn : 0 < n) (hp : Starts U e)
    (hb : Bound (inward (5*e) e) U (-(5*(e:ℤ)*e))) (hq : q < 5*n+5) :
    (e-1)*n ≤ g.rootMultiplicity z := by
  apply h.unit_order_before (L := 5*e) path hw he hn hp
  · push_cast
    exact hb
  rw [mul_comm 5 e,mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

namespace Approx

theorem origin_start (h : border P = X^i*(X+C z)^j) (hz : z ≠ 0) : Starts P i := by
  have hn := mul_ne_zero (pow_ne_zero i (X_ne_zero (R := K))) (pow_ne_zero j (X_add_C_ne_zero z))
  refine ⟨h.trans_ne hn,?_⟩
  rw [h,← row_order_zero,rootMultiplicity_mul hn,row_order_zero,natTrailingDegree_X_pow,
    rootMultiplicity_eq_zero (by simp [IsRoot,hz]),add_zero]

theorem two_divisors (hz : z ≠ 0) (hi : i ≤ g.natTrailingDegree)
    (hj : j ≤ g.rootMultiplicity (-z)) : X^i*(X+C z)^j ∣ g := by
  have hc := coprime_linear (z := -z) (v := X) (by simp [hz])
  rw [map_neg,sub_neg_eq_add] at hc
  refine hc.symm.pow.mul_dvd ?_ ?_
  · have hp := pow_rootMultiplicity_dvd g 0
    rw [map_zero,sub_zero,row_order_zero] at hp
    exact (pow_dvd_pow _ hi).trans hp
  · have hp := pow_rootMultiplicity_dvd g (-z)
    rw [map_neg,sub_neg_eq_add] at hp
    exact (pow_dvd_pow _ hj).trans hp

end Approx

end J2
