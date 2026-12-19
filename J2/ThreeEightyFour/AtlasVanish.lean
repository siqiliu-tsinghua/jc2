module

public import J2.ThreeEightyFour.AtlasCandidate

/-! # Vanishing of the low rows after the projections -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial GD TwoForty.Fifteen

variable {K : Type*} [Field K] {A B P Q D E T F a b : K[X]} {q n i : ℕ} {c : K} {p : ℕ}

set_option maxHeartbeats 800000

theorem Lower.vanish [CharP K p] (h : Lower q A D P T F)
    (hp : 40 < p) (hq : q = 6 ∨ q = 7) (ha : A.natDegree = 2*q)
    (hP : P = 0) (ht : ∀ i ≤ 14-2*q, T.coeff i = 0) (hf : F.coeff q = 0) : False := by
  subst P
  have na : A ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at ha
    omega
  have n4 : (4:K[X]) ≠ 0 := by
    simpa only [Nat.cast_ofNat,map_ofNat] using
      C_ne_zero.mpr (Good.natCast_nonzero (K := K) (by decide : 0 < 4) (by omega : 4 < p))
  have n2 : (2:K) ≠ 0 := by
    simpa using Good.natCast_nonzero (K := K) (by decide : 0 < 2) (by omega : 2 < p)
  have t : T = 0 := by
    by_contra ne
    have h1 := h.short
    simp only [variation,divX_zero,map_zero,zero_mul,add_zero,mul_zero,sub_zero,delta,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at h1
    rw [natDegree_mul (mul_ne_zero n4 na) ne,natDegree_mul n4 na,natDegree_ofNat,ha] at h1
    apply leadingCoeff_ne_zero.mpr ne
    exact ht T.natDegree (by omega)
  subst T
  have nf : F ≠ 0 := by simpa using h.nonzero
  have dh : (theta 2 1 F A).natDegree ≤ 1 := by
    have he : theta 2 1 F A =
        X*secondRow A (variation 2 A 0) 0 D (variation 3 D 0) F := by
      simp only [theta,GD.radial,variation,secondRow,divX_zero,map_zero,Nat.cast_ofNat,Nat.cast_one]
      ring
    rw [he]
    exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le h.equation)
  have zz := coeff_eq_zero_of_natDegree_lt (dh.trans_lt (by omega : 1 < F.natDegree+A.natDegree))
  rw [theta_top,mul_eq_zero_iff_right (leadingCoeff_ne_zero.mpr na),
    mul_eq_zero_iff_right (leadingCoeff_ne_zero.mpr nf),sub_eq_zero,ha] at zz
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul] at zz
  have df := h.df
  have hfq := Good.cast_inj_below (K := K) (by omega : F.natDegree < p) (by omega : q < p)
    (mul_left_cancel₀ n2 zz)
  rw [← hfq,coeff_natDegree] at hf
  exact leadingCoeff_ne_zero.mpr nf hf

end J2.ThreeEightyFour.Atlas
