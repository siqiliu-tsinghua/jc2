module

public import J2.Quartic.Critical

/-! # Removing the unique resonance in the first two variations -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B D H F I G L N R : Polynomial K} {J : K}

def op (m n : ℕ) (A N : Polynomial K) :=
  (m:Polynomial K)*N*derivative A-n*A*derivative N

theorem trim {m n t : ℕ} (hn : 0 < n) (ha : A.natDegree = 8)
    (hr : 0 < R.natDegree) (ht : m*8 = n*R.natDegree)
    (hc : (op m n A R).natDegree ≤ 7+t)
    (hf : (op m n A N).natDegree ≤ 7+t) :
    ∃ b : K, (N-C b*R).natDegree ≤ t := by
  have large : ∀ P : Polynomial K, (op m n A P).natDegree ≤ 7+t →
      t < P.natDegree → R.natDegree = P.natDegree := by
    intro P hp hj
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [← ht,← ha]
    exact leading m n (by omega) (by omega) (rfl : _ = op m n A P) (by omega)
  by_cases hl : N.natDegree ≤ t
  · exact ⟨0,by simpa using hl⟩
  obtain ⟨b,hb⟩ := lower_natDegree (ne_zero_of_natDegree_gt hr)
    (ne_zero_of_natDegree_gt (lt_of_not_ge hl)) (large N hf (lt_of_not_ge hl)) (by omega)
  have he : op m n A (N-C b*R) = op m n A N-C b*op m n A R := by
    simp only [op,derivative_sub,derivative_mul,derivative_C]
    ring
  have hu : (op m n A (N-C b*R)).natDegree ≤ 7+t := by
    rw [he]
    exact (natDegree_sub_le _ _).trans (max_le hf ((natDegree_C_mul_le _ _).trans hc))
  refine ⟨b,?_⟩
  by_contra! h
  exact hb.ne ((large _ hu h).symm.trans (large _ hf (lt_of_not_ge hl)))

namespace System

variable (h : System A B D H F I G L J)
include h

theorem fdeg : F.natDegree ≤ 8 := by
  by_cases he : F = 0
  · simp [he]
  have ha := h.a
  have hn := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hd := h.disc_bound
  have ht : (4*A*F).natDegree ≤ 16 := by
    rw [show 4*A*F = disc A D F + D^2 by unfold disc; ring]
    exact natDegree_add_le_of_degree_le (by omega) (by rw [natDegree_pow]; have := h.d; omega)
  rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero hn he),natDegree_mul hn he] at ht
  omega

theorem first_form :
    ∃ (S : Polynomial K) (k : K), S.natDegree ≤ 1 ∧
      D = 4*S*derivative A-2*derivative S*A ∧
      H-C k*A = 4*S*derivative B-3*derivative S*B := by
  let N := 2*A*H-3*B*D
  have he : op 2 1 A N = 2*C J*D := by
    norm_num [N,op,derivative_mul,map_ofNat]
    linear_combination 2*D*h.top-A*h.first
  have hr : op 2 1 A (A^2) = 0 := by
    norm_num [op,derivative_pow,map_ofNat]
    ring
  have hl : (op 2 1 A N).natDegree ≤ 7+1 := by
    rw [he,mul_assoc]
    refine natDegree_mul_le.trans ?_
    norm_num [natDegree_C_mul h.j]
    exact h.d
  obtain ⟨b,hb⟩ := trim (m := 2) (n := 1) (R := A^2) (by decide) h.a
    (by rw [natDegree_pow,h.a]; decide) (by rw [natDegree_pow,h.a])
    (by rw [hr]; simp) hl
  let S := C (4*J)⁻¹*(N-C b*A^2)
  have hj := h.j
  have hs : N-C b*A^2 = 4*C J*S := by
    have hq : 4*C J*C (4*J)⁻¹ = 1 := by
      rw [← map_ofNat (C (R := K)) 4,← map_mul,← map_mul,mul_inv_cancel₀ (by simp [hj]),map_one]
    rw [show 4*C J*S = (4*C J*C (4*J)⁻¹)*(N-C b*A^2) from (mul_assoc _ _ _).symm,hq,one_mul]
  have hd : D = 4*S*derivative A-2*derivative S*A := by
    have hh := congrArg (op 2 1 A) hs
    norm_num [op,derivative_pow,derivative_mul,map_ofNat] at he hh
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:Polynomial K) ≠ 0) (C_ne_zero.mpr hj))
    linear_combination hh-he
  refine ⟨S,b/2,(natDegree_C_mul_le _ _).trans hb,hd,?_⟩
  have hn := ne_zero_of_natDegree_gt (show 0 < A.natDegree by rw [h.a]; decide)
  have hk : 2*C (b/2) = C b := by
    rw [← map_ofNat (C (R := K)) 2,← map_mul,show (2:K)*(b/2) = b by ring]
  dsimp only [N] at hs
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:Polynomial K) ≠ 0) hn)
  linear_combination hs+3*B*hd-4*S*h.top-A^2*hk

end System
end J2.Quartic
