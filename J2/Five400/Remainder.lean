module

public import J2.Five400.Leading

/-! # The three prescribed moments of the monic leading pair -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


omit [CharZero K] [IsAlgClosed K]

theorem skip (h : Amplitude A B 0) (hd : A.natDegree = 9)
    (hw : W.natDegree < 9) (he : A ∣ B-W) : W.coeff 8 = 0 := by
  obtain ⟨T,ht,hc,hh⟩ := h
  rw [hd] at ht hc
  have hg : A ∣ W-T := by simpa using dvd_sub hh he
  have hw' := eq_zero_of_dvd_of_natDegree_lt hg
    (by rw [hd]; exact (natDegree_sub_le ..).trans_lt (max_lt hw ht))
  rw [sub_eq_zero.mp hw',hc,zero_mul]

theorem Leading.quotient (h : Leading A B 1 1 J) :
    ∃ T W, T.natDegree = 3 ∧ T.coeff 3 = 1 ∧ W.natDegree ≤ 8 ∧
      W.coeff 8 = 1 ∧ W.coeff 7 = A.coeff 8 ∧ W.coeff 6 = A.coeff 7 ∧ B = A*T+W := by
  have ha : A.natDegree = 9 := h.pair.da
  have hb : B.natDegree = 12 := h.pair.db
  have ma : A.leadingCoeff = 1 := by rw [← coeff_natDegree,ha,h.pair.leadA,one_pow]
  have mb : B.leadingCoeff = 1 := by rw [← coeff_natDegree,hb,h.pair.leadB,one_pow]
  obtain ⟨W,hw,h8,T,hT⟩ := h.zero
  rw [ha] at hw h8
  rw [ma,mul_one] at h8
  have htw : (B-W).natDegree = 12 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),hb]
  have hn := ne_zero_of_natDegree_gt (show 0 < (B-W).natDegree by omega)
  rw [hT] at hn htw
  rw [natDegree_mul (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2,ha] at htw
  have hd : T.natDegree = 3 := by omega
  have hc : T.coeff 3 = 1 := by
    have hh := leadingCoeff_sub_of_degree_lt (p := B) (q := W)
      (degree_lt_degree (by omega))
    rw [hT,leadingCoeff_mul,mb,ma,one_mul,← coeff_natDegree,hd] at hh
    exact hh
  let H := X*W-A
  have hh : H.natDegree < 9 := by
    apply degree_drop _ _ (by decide)
    · unfold H
      compute_degree!; omega
    · rw [show H = X*W-A from rfl,coeff_sub,coeff_X_mul,h8,h.pair.leadA,one_pow,sub_self]
  have he : A ∣ X*B-H := ⟨X*T+1,by unfold H; linear_combination X*hT⟩
  have h7 := skip h.one ha hh he
  have hl : H.natDegree < 8 := degree_drop (by omega) h7 (by decide)
  have h6 := skip h.two ha (W := X*H) (by compute_degree!; omega)
    (by rw [sq,mul_assoc,← mul_sub]; exact dvd_mul_of_dvd_right he _)
  rw [coeff_X_mul,show H = X*W-A from rfl,coeff_sub,coeff_X_mul,sub_eq_zero] at h6
  rw [show H = X*W-A from rfl,coeff_sub,coeff_X_mul,sub_eq_zero] at h7
  exact ⟨T,W,hd,hc,by omega,h8,h7,h6,sub_eq_iff_eq_add.mp hT⟩
end J2.Five400
