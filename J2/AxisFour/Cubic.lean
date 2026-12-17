module

public import J2.AxisFour.Division

/-! # Eliminating a cubic remainder by exact divisibility -/

@[expose] public section
noncomputable section
namespace J2.AxisFour
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {p q T r A B D w : K[X]} {c : K} {k : ℕ}

namespace Reduction
variable (h : Reduction p q T r A B c k)
include h

theorem estimate (hw : w = 3*B+4*C c) (h₁ : k = 2 ∨ k = 4) :
    (r^3-2*T^2*w).natDegree ≤ max k (r.natDegree+B.natDegree) := by
  have ha := h.quotient
  have hr := h.minor
  have hl : (8*(r^3-2*T^2*w)).natDegree ≤ max k (r.natDegree+B.natDegree) := by
    rw [show 8*(r^3-2*T^2*w) = error T r A B c + (72*r*B - 9*A^2 + 64*C c*r) by
      rw [hw,error]; ring]
    exact (natDegree_add_le ..).trans (max_le (h.bound.trans (le_max_left _ _))
      (by compute_degree; all_goals omega))
  rw [← map_ofNat C (n := 8),natDegree_C_mul (by norm_num : (8:K) ≠ 0)] at hl
  exact hl

theorem either (hw : w = 3*B+4*C c) (h₁ : k = 2 ∨ k = 4) (hn : w ≠ 0) :
    k = 4 ∧ r.natDegree = 3 ∧ w.natDegree = 1 ∧ B.natDegree = 1 := by
  have ht := h.major
  have hr := h.minor
  have hb := h.remainder
  have he := h.estimate hw h₁
  have hd : (2*T^2*w).natDegree = 2*k+w.natDegree := by
    rw [natDegree_mul (mul_ne_zero (by norm_num : (2:K[X]) ≠ 0)
      (pow_ne_zero 2 (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega)))) hn,
      ← map_ofNat C (n := 2),natDegree_C_mul (by norm_num : (2:K) ≠ 0),natDegree_pow,ht]
  have hh : (r^3).natDegree = (2*T^2*w).natDegree := by
    rcases lt_trichotomy (r^3).natDegree (2*T^2*w).natDegree with hu|hu|hu
    · rw [natDegree_sub_eq_right_of_natDegree_lt hu] at he
      omega
    · exact hu
    rw [natDegree_sub_eq_left_of_natDegree_lt hu] at he
    omega
  rw [natDegree_pow] at hh
  refine ⟨by omega,by omega,by omega,?_⟩
  have hb₁ : w.natDegree ≤ B.natDegree := by rw [hw]; compute_degree
  have hb₂ : (3*B).natDegree ≤ w.natDegree := by
    rw [show 3*B = w-4*C c by rw [hw]; ring]
    compute_degree
  rw [← map_ofNat C (n := 3),natDegree_C_mul (by norm_num : (3:K) ≠ 0)] at hb₂
  omega

/-- In the only remaining case the error of degree at most four gives
an exact identity after multiplication by the cubic remainder. -/
theorem exact_square (hw : w = 3*B+4*C c) (h₁ : k = 2 ∨ k = 4) (hn : w ≠ 0) :
    A^2 = 2*w*r := by
  obtain ⟨rfl,hr,_,hb⟩ := h.either hw h₁ hn
  have ht := h.major
  have he : (r^3-2*T^2*w).natDegree ≤ 4 := by
    exact (h.estimate hw (.inr rfl)).trans (by omega)
  have ha : (T^2*(A^2-2*w*r)).natDegree ≤ 7 := by
    rw [show T^2*(A^2-2*w*r) = r*(r^3-2*T^2*w) - 2*B*r^2+B^2 by
      linear_combination -(r^2+T*A-B)*h.square]
    apply (natDegree_add_le ..).trans
    exact max_le ((natDegree_sub_le ..).trans
      (max_le (natDegree_mul_le.trans (by omega)) (by compute_degree; all_goals omega)))
      (by compute_degree; all_goals omega)
  by_contra hh
  rw [natDegree_mul (pow_ne_zero 2 (ne_zero_of_natDegree_gt (show 0 < T.natDegree by omega)))
    (sub_ne_zero.mpr hh),natDegree_pow,ht] at ha
  omega

theorem vanishing (hw : w = 3*B+4*C c) (h₁ : k = 2 ∨ k = 4) : w = 0 := by
  by_contra hn
  obtain ⟨hk,hr,hd,hb⟩ := h.either hw h₁ hn
  have he := h.exact_square hw h₁ hn
  have h₂ : (2:K[X]) ≠ 0 := by norm_num
  have ha : A.natDegree = 2 := by
    have hh := congrArg natDegree he
    rw [natDegree_pow,natDegree_mul (mul_ne_zero h₂ hn)
      (ne_zero_of_natDegree_gt (show 0 < r.natDegree by omega)),
      natDegree_mul h₂ hn,natDegree_ofNat] at hh
    omega
  have hp := (irreducible_of_degree_eq_one (p := w) (by
    rw [degree_eq_natDegree hn,hd]; norm_num)).prime
  obtain ⟨L,hl⟩ := hp.dvd_of_dvd_pow (show w ∣ A^2 by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hL : 2*r = A*L := by
    apply mul_left_cancel₀ hn
    linear_combination -he+A*hl
  have hA : A ∣ r := by
    refine ⟨C (2:K)⁻¹*L,?_⟩
    apply mul_left_cancel₀ h₂
    rw [hL,show 2*(A*(C (2:K)⁻¹*L)) = (2*C (2:K)⁻¹)*(A*L) by ring,
      ← map_ofNat C (n := 2),← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one,one_mul]
  have hB : A ∣ B := by
    rw [show B = r^2-T*A by linear_combination -h.square]
    exact dvd_sub (dvd_pow hA (by decide : 2 ≠ 0)) (dvd_mul_left _ _)
  have := natDegree_le_of_dvd hB (ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega))
  omega

end Reduction

end J2.AxisFour
