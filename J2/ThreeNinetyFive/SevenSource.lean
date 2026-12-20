module

public import J2.ThreeNinetyFive.SevenFrob
public import J2.Good.Polynomial
public import J2.Good.Closed

/-! # A unit normalized angular source fixed by the 42nd Frobenius iterate -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open Polynomial Good IsLocalRing

variable {K : Type*} [Field K]
    {f g A B R S F G : K[X]} {a b c d u v J x y z t : K} {n : ℕ}

def src (f g : K[X]) := -2*f.coeff 5*g.coeff 6

theorem angular (h : Good.Segment 8 7 11 f g) (df : f.natDegree = 5) (dg : g.natDegree = 6) :
    GD.theta 8 7 f g = C (src f g)*X^11 := by
  ext i
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy i 11 with hi|rfl|hi
  · rw [ite_eq_right hi.ne]
    exact X_pow_dvd_iff.mp h.gap _ hi
  · rw [ite_eq_left rfl]
    have ht := GD.theta_top 8 7 f g
    rw [← coeff_natDegree,← coeff_natDegree,df,dg] at ht
    norm_num at ht
    unfold src
    linear_combination ht
  rw [ite_eq_right hi.ne']
  exact coeff_eq_zero_of_natDegree_lt ((GD.theta_le 8 7 f g).trans_lt (by omega))

variable [CharP K 47]

theorem source (h : Good.Segment 8 7 11 f g) (df : f.natDegree = 5) (dg : g.natDegree = 6) :
    f.coeff 1 ≠ 0 ∧ src f g ≠ 0 ∧
    φ K (src f g * (f.coeff 1)⁻¹^11) = src f g * (f.coeff 1)⁻¹^11 := by
  have he := angular h df dg
  have hn := nonzero h.f0 h.g0 df dg he
  have h₂ := natCast_nonzero (K:=K) (by decide : 0 < 2) (by decide : 2 < 47)
  have hv : src f g ≠ 0 := by
    unfold src
    rw [← df,← dg,coeff_natDegree,coeff_natDegree]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by simpa using h₂))
      (leadingCoeff_ne_zero.mpr (Good.ne_zero h.f0))) (leadingCoeff_ne_zero.mpr (Good.ne_zero h.g0))
  let t := (f.coeff 1)⁻¹
  have ht := inv_ne_zero hn
  have eq : GD.theta 8 7 (Good.dilate t f) (Good.dilate t g) = C (src f g*t^11)*X^11 := by
    rw [← bracket_eq,bracket_dilate,bracket_eq,he,map_mul,dilate_C,map_pow,dilate_X,
      mul_pow,← mul_assoc,← map_pow,← map_mul]
  obtain ⟨σ,hs,h₁,hv',ha⟩ := encode (by simp [coeff_dilate,h.f0]) (by simp [coeff_dilate,h.g0])
    (by simp [Good.dilate,natDegree_comp,natDegree_C_mul ht,df,t])
    (by simp [Good.dilate,natDegree_comp,natDegree_C_mul ht,dg,t]) eq
  rw [coeff_dilate,pow_one,mul_inv_cancel₀ hn] at h₁
  exact ⟨hn,hv,by rw [← ha]; exact fixed_lead hs h₁ hv'⟩

end J2.ThreeNinetyFive.Seventh
