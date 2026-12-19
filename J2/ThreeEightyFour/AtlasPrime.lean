module

public import J2.ThreeEightyFour.AtlasMidpoint
public import J2.TwoForty.Fifteen.Normalize
public import J2.Good.Specialize
public import J2.Good.Closed
public import J2.Good.Polynomial
public import J2.GD.Reflection

/-! # Good reduction for the two long angular pairs -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial GD Good IsLocalRing TwoForty.Fifteen
open Discriminant (Angle)

variable {K : Type*} [Field K] {A D : K[X]} {p q n : ℕ} {d J : K}

/-- The information about the leading pair that must survive reduction. -/
structure Apex (q : ℕ) (A D : K[X]) : Prop where
  ma : A.Monic
  md : D.Monic
  da : A.natDegree = 2*q
  dd : D.natDegree = 3*q
  za : A.coeff 0 = 0
  zd : D.coeff 0 = 0
  sa : A.coeff 1 ≠ 0
  sd : D.coeff 1 ≠ 0
  gap : (A^3-D^2).natDegree ≤ q+2

private theorem turn (ha : A.Monic) (da : A.natDegree = n)
    (za : A.coeff 0 = 0) (_hn : 0 < n) :
    (reflect n A).coeff 0 = 1 ∧ (reflect n A).natDegree < n := by
  have h : (reflect n A).coeff 0 = 1 := by
    rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,← da,ha.coeff_natDegree]
  refine ⟨h,lt_of_le_of_ne (natDegree_reflect_le.trans (max_le le_rfl da.le)) ?_⟩
  intro ht
  have he : (reflect n A).coeff n = 0 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,za]
  have hl := coeff_natDegree (p := reflect n A)
  rw [ht,he,eq_comm,leadingCoeff_eq_zero] at hl
  simp [hl] at h

variable {O : ValuationSubring K} {B : Polynomial (ResidueField O)}

private theorem unturn (ha : A.Monic) (da : A.natDegree = n) (hn : 0 < n)
    (hd : d ≠ 0) (h : RedPoly O (Good.dilate d (reflect n A)) B)
    (hb : B.natDegree = n-1) :
    ∃ U, RedPoly O (normalize d⁻¹ n A) U ∧ U.Monic ∧ U.natDegree = n ∧
      U.coeff 0 = 0 ∧ U.coeff 1 ≠ 0 := by
  have h₀ := h.coeff 0
  rw [coeff_dilate,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,← da,
    ha.coeff_natDegree,pow_zero,mul_one] at h₀
  have hu : B.coeff 0 = 1 := h₀.unique (Red.one O)
  have he : RedPoly O (normalize d⁻¹ n A) (reflect n B) := by
    obtain ⟨U,hU,rfl⟩ := h
    refine ⟨reflect n U,?_,?_⟩
    · ext i
      rw [coeff_map,coeff_reflect,← coeff_map,hU,coeff_dilate,coeff_reflect,revAt_invol,
        TwoForty.Fifteen.normalize,zoom_coeff]
      rcases le_or_gt i n with hi|hi
      · rw [revAt_le hi,inv_pow,inv_inv,inv_pow,pow_sub₀ _ hd hi]
        ring
      rw [coeff_eq_zero_of_natDegree_lt (da.trans_lt hi)]
      ring
    · ext i
      rw [coeff_map,coeff_reflect,coeff_reflect,coeff_map]
  have hx : (reflect n B).coeff n = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,hu]
  have hy : (reflect n B).natDegree = n := le_antisymm
    (natDegree_reflect_le.trans (max_le le_rfl (by omega))) (le_natDegree_of_ne_zero
      (hx.trans_ne one_ne_zero))
  refine ⟨_,he,?_,hy,?_,?_⟩
  · rw [Monic,leadingCoeff,hy,hx]
  · rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,
      coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [coeff_reflect,revAt_le hn,← hb,coeff_natDegree,leadingCoeff_ne_zero]
  intro h₁
  simp [h₁] at hu

variable [CharZero K] [IsAlgClosed K]

theorem specialize_angle (h : Angle A D J) (ha : A.Monic) (hd : D.Monic)
    (da : A.natDegree = 2*q) (dd : D.natDegree = 3*q) (hq : 6 ≤ q)
    (O : ValuationSubring K) [CharP (ResidueField O) p] (hp : 6*q < p) :
    ∃ (t : K) (U V : Polynomial (ResidueField O)), t ≠ 0 ∧
      RedPoly O (normalize t (2*q) A) U ∧ RedPoly O (normalize t (3*q) D) V ∧ Apex q U V := by
  have := closed_residue O
  obtain ⟨hf,df⟩ := turn ha da h.za (by omega)
  obtain ⟨hg,dg⟩ := turn hd dd h.zb (by omega)
  have hh := reflect_theta da.le dd.le (by omega : 3*(2*q) = 2*(3*q))
  have he : theta 3 2 A D = -(C J*X^2) := by
    rw [theta_eq]; push_cast; linear_combination -X*h.eqn
  rw [he,reflect_neg,reflect_C_mul,reflect_monomial,revAt_le (by omega),neg_inj] at hh
  have hx := theta_le 3 2 (reflect (2*q) A) (reflect (3*q) D)
  rw [← hh,natDegree_C_mul h.ne,natDegree_X_pow] at hx
  have hj : Jet 3 2 (2*q+3*q-2) (reflect (2*q) A) (reflect (3*q) D) := by
    apply (jet_iff (by decide : 0 < 2) (by rw [← coeff_zero_eq_eval_zero,hf])
      (by rw [← coeff_zero_eq_eval_zero,hg])).mpr
    rw [← hh]
    exact dvd_mul_left _ _
  obtain ⟨d,F,G,_,hn,hF,hG,_,dF,dG,_⟩ := Good.specialize (p := p) (residue O)
    (by decide) (by decide) hf hg h.ne hh.symm (by omega) (by omega) (by omega)
    hj (by omega) (by omega) (by omega)
  obtain ⟨U,hu,mu,du,zu,su⟩ := unturn (O := O) ha da (by omega) hn ⟨F,hF,rfl⟩
    (dF.trans (by omega))
  obtain ⟨V,hv,mv,dv,zv,sv⟩ := unturn (O := O) hd dd (by omega) hn ⟨G,hG,rfl⟩
    (dG.trans (by omega))
  refine ⟨_,_,_,inv_ne_zero hn,hu,hv,mu,mv,du,dv,zu,zv,su,sv,
    ((hu.pow 3).sub (hv.pow 2)).degree ?_⟩
  have ht : normalize d⁻¹ (2*q) A ^ 3-normalize d⁻¹ (3*q) D ^ 2 =
      C ((d⁻¹)^(6*q))⁻¹ * Good.dilate d⁻¹ (A^3-D^2) := by
    rw [TwoForty.Fifteen.normalize,TwoForty.Fifteen.normalize,zoom,zoom,mul_pow,mul_pow,
      ← map_pow C,← map_pow C,inv_pow (_ ^ _) 3,inv_pow (_ ^ _) 2,← pow_mul,← pow_mul,
      show 2*q*3=6*q by omega,
      show 3*q*2=6*q by omega,map_sub,map_pow,map_pow,mul_sub]
  rw [ht]
  exact (natDegree_C_mul_le ..).trans ((Good.dilate_degree ..).trans
    (h.gap_degree ha hd da).2.le)

end J2.ThreeEightyFour.Atlas
