module

public import J2.GD.QuadraticVariation

/-! # The cubic variation and the free scalar in a two-to-three terminal angle -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B a b N : K[X]} {L : K}

/-- In a two-to-three angle the high-degree solution of the second
linearized equation can be removed by subtracting a multiple of B. -/
theorem cubic_part (ha : 0 < A.natDegree) (hb : 2*B.natDegree = 3*A.natDegree)
    (hL : 2*A*derivative B-3*derivative A*B = C L)
    (he : (theta 3 2 A N).natDegree ≤ A.natDegree+3) :
    ∃ c : K, (N-C c*B).natDegree ≤ 3 := by
  have resonance (W : K[X]) (hw : (theta 3 2 A W).natDegree ≤ A.natDegree+3)
      (hn : 3 < W.natDegree) : W.natDegree = B.natDegree := by
    by_contra h
    have ha' := ne_zero_of_natDegree_gt ha
    have hw' : W ≠ 0 := by intro e; rw [e,natDegree_zero] at hn; omega
    have hd := (theta_degree (m := 3) (n := 2) ha' hw' (by omega)).2
    omega
  by_cases hn : N.natDegree ≤ 3
  · exact ⟨0,by simpa using hn⟩
  have hn' : N ≠ 0 := by intro e; rw [e,natDegree_zero] at hn; omega
  have hb' := ne_zero_of_natDegree_gt (show 0 < B.natDegree by omega)
  have h := resonance _ he (by omega)
  obtain ⟨c,hc⟩ := lower_natDegree hb' hn' h.symm (by omega)
  have hh : (theta 3 2 A (N-C c*B)).natDegree ≤ A.natDegree+3 := by
    rw [theta_sub,theta_scale,show theta 3 2 A B = -(C L*X) by
      rw [theta_eq]; norm_num; linear_combination -X*hL]
    refine (natDegree_sub_le ..).trans (max_le he ((natDegree_C_mul_le ..).trans ?_))
    rw [natDegree_neg]
    exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X]; omega)
  refine ⟨c,?_⟩
  by_contra! h'
  have := resonance _ hh h'
  omega

theorem cubic_variation (ha : 0 < A.natDegree) (hb : 2*B.natDegree = 3*A.natDegree)
    (hL : 2*A*derivative B-3*derivative A*B = C L) (hn : L ≠ 0)
    (h : -3*derivative a*B+2*A*derivative b-derivative A*b = 0)
    (hd : a.natDegree ≤ A.natDegree+2) :
    ∃ (H : K[X]) (c : K), H.natDegree ≤ 3 ∧
      3*a = 3*H*derivative A-2*derivative H*A+C c ∧
      b = H*derivative B-derivative H*B := by
  let N := 3*B*a-2*A*b
  have ht : theta 3 2 A N = C (-3*L)*(X*a) := by
    rw [theta_eq]
    unfold N
    simp only [derivative_mul,map_sub,derivative_ofNat,map_mul,map_neg,map_ofNat]
    norm_num
    linear_combination 2*X*A*h-3*X*a*hL
  obtain ⟨c,hc⟩ := cubic_part ha hb hL (N := N) (by
    rw [ht]
    exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by rw [natDegree_X]; omega)))
  let H := C (-L⁻¹)*(N-C c*B)
  have he : N = -C L*H+C c*B := by
    unfold H
    rw [← mul_assoc,neg_mul,← map_mul,mul_neg,mul_inv_cancel₀ hn,map_neg,map_one]
    ring
  have hs : 3*a = 3*H*derivative A-2*derivative H*A+C c := by
    rw [he,theta_eq] at ht
    simp only [derivative_add,derivative_mul,derivative_C,map_neg,map_mul,map_ofNat,
      zero_mul,zero_add] at ht
    norm_num at ht
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (C_ne_zero.mpr hn))
    linear_combination ht + X*C c*hL
  refine ⟨H,c,(natDegree_C_mul_le ..).trans hc,hs,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K[X]) ≠ 0)
    (ne_zero_of_natDegree_gt ha))
  unfold N at he
  linear_combination -he+B*hs-H*hL

end J2.GD
