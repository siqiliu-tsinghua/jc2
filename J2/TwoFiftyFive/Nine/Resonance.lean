module

public import J2.TwoFiftyFive.Nine.Layers

/-! # Removing the unique homogeneous term in the first variation -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

variable {K : Type*} [Field K] {P Q W : Plane K} {J B L : K}
    {g l p q H Z : Polynomial K} {i j n : ℕ}

theorem indicial [CharZero K] {k : ℕ} (hg : g.coeff 0 ≠ 0)
    (hd : X^n ∣ g*(GD.radial H-(k:Polynomial K)*H)-2*GD.radial g*H)
    (hz : H.coeff k = 0) : X^n ∣ H := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv := ih ((pow_dvd_pow _ (Nat.le_succ n)).trans hd)
    have he : X^(n+1) ∣ 2*GD.radial g*H := by
      rw [pow_succ',GD.radial]
      exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hv
    have hh := dvd_add hd he
    rw [sub_add_cancel,GD.xpow_cancel (by rwa [← coeff_zero_eq_eval_zero] : g.eval 0 ≠ 0)] at hh
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact X_pow_dvd_iff.mp hv i hl
    by_cases h : i = k
    · rwa [h]
    have hj := X_pow_dvd_iff.mp hh i hi
    rw [coeff_sub,GD.radial_coeff,coeff_natCast_mul,← sub_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))

def trim (g q : Polynomial K) (c : K) := q-C c*X^5*g

theorem wedge_trim (g l p q : Polynomial K) (c : K) :
    wedge g l p (trim g q c) = wedge g l p q-X^5*(C (2*c)*g*g) := by
  rw [map_mul,map_ofNat]
  unfold wedge trim; ring

namespace Layers

variable (h : Layers B L g l p q)
include h

theorem trim_law (c : K) : Layers B L g l p (trim g q c) := by
  refine ⟨h.nz,h.source,h.unit,h.first,h.second,h.third,?_,h.initial,?_⟩
  · unfold trim
    refine (natDegree_sub_le _ _).trans (max_le h.fourth (natDegree_mul_le.trans ?_))
    have h₅ := natDegree_C_mul_le c (X^5)
    rw [natDegree_X_pow] at h₅
    have := h.first
    omega
  rw [wedge_trim,← h.variation]
  congr 1
  norm_num [trim,tangent,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem equation :
    C B*(g*(GD.radial (wedge g l p q)-5*wedge g l p q)-2*GD.radial g*wedge g l p q) =
      X*bracket g l*(6*g-2*C B*p) := by
  have he := h.variation
  unfold GD.radial wedge tangent bracket at *
  linear_combination g*he

theorem divisible [CharZero K] (hz : (wedge g l p q).coeff 5 = 0) :
    X^22 ∣ wedge g l p q := by
  apply indicial h.unit _ hz
  apply (GD.xpow_cancel (f := C B) (by simpa using h.nz)).mp
  rw [Nat.cast_ofNat,h.equation,h.initial]
  rw [mul_left_comm X,← pow_succ' X 21]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end Layers

theorem Layers.linear [CharZero K] (h : Layers B L g l p q) :
    ∃ c v z : K, wedge g l p (trim g q c) = -C L*X^22*(C v+C z*X) := by
  let c := (wedge g l p q).coeff 5/(2*(g.coeff 0)^2)
  let u := trim g q c
  have ht := h.trim_law c
  have hc : (wedge g l p u).coeff 5 = 0 := by
    have he : 2*c*g.coeff 0*g.coeff 0 = (wedge g l p q).coeff 5 := by
      have hn := h.unit
      unfold c
      field_simp
    rw [show u = _ from rfl,wedge_trim,coeff_sub,← zero_add 5,
      coeff_X_pow_mul,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_C,
      ← coeff_zero_eq_eval_zero,he,zero_add,sub_self]
  have hd := ht.divisible hc
  have hu : IsUnit (-C L) := (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h.source)).neg
  have hh : -C L*X^22 ∣ wedge g l p u := by
    obtain ⟨A,ha⟩ := hd
    rw [ha,mul_comm (-C L)]
    exact mul_dvd_mul_left _ hu.dvd
  obtain ⟨H,hH⟩ := hh
  have hl : (wedge g l p u).natDegree ≤ 23 := by
    unfold wedge
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [mul_assoc,← map_ofNat (C : K →+* Polynomial K) 2]
      exact (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (add_le_add h.first ht.fourth))
    rw [mul_assoc,← map_ofNat (C : K →+* Polynomial K) 3]
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans ((add_le_add h.second h.third).trans (by decide)))
  have h₁ : H.natDegree ≤ 1 := by
    by_cases hz : H = 0
    · simp [hz]
    rw [hH,mul_assoc,← map_neg,natDegree_C_mul (neg_ne_zero.mpr h.source),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow] at hl
    omega
  refine ⟨c,H.coeff 0,H.coeff 1,hH.trans ?_⟩
  congr 1
  simpa [Finset.sum_range_succ] using H.as_sum_range_C_mul_X_pow' (n := 2) (by omega)

end J2.TwoFiftyFive.Nine
