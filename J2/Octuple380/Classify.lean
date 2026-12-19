module

public import J2.Octuple380.Shape
public import J2.Octuple380.ChartA
public import J2.Octuple380.ChartB
public import J2.Octuple380.ChartC

/-! # Exhausting the degree bounds by the six verified charts -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD Test
variable [CharP K 7]

omit [CharP K 7] in
theorem Feasible.same (s : Feasible A B 1 1) :
    A.coeff 1 = B.coeff 1 ∧ A.coeff 2 = B.coeff 2 ∧ A.coeff 3 ≠ B.coeff 3 := by
  have he := s.matching
  have hg := s.distinct
  simp only [gap,one_pow,mul_one] at he hg
  exact ⟨he.coeff (by decide),he.coeff (by decide),sub_ne_zero.mp hg⟩

theorem Feasible.caseA (s : Feasible A B 1 1) (hb : B.natDegree ≤ 0) (ha : A.coeff 3 = 1) :
    False := by
  have hz (i : ℕ) (hi : 0 < i) := coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi)
  apply excludeA (e := ⟨A.coeff 4,0,fun _ => 0⟩) _ s
  simp only [Chart.fits,chartA,Check.Lanes.Form.eval_fst]
  repeat rw [Check.Lanes.Form.eval_ofNat]
  repeat rw [Nat.cast_zero]
  repeat rw [Nat.cast_one]
  have hc : (1:K[X]).coeff 1 = 0 := by simp [coeff_one]
  exact ⟨s.same.1.trans (hz 1 (by decide)),s.same.2.1.trans (hz 2 (by decide)),ha,trivial,
    hz 1 (by decide),hz 2 (by decide),hz 3 (by decide),hc,hc⟩

theorem Feasible.caseB (s : Feasible A B 1 1) (da : A.natDegree ≤ 3)
    (db : B.natDegree ≤ 2) (ha : A.coeff 3 = 1) : False := by
  apply excludeB (e := ⟨B.coeff 1,B.coeff 2,fun _ => 0⟩) _ s
  simp only [Chart.fits,chartB,Check.Lanes.Form.eval_fst,Check.Lanes.Form.eval_snd]
  repeat rw [Check.Lanes.Form.eval_ofNat]
  repeat rw [Nat.cast_zero]
  repeat rw [Nat.cast_one]
  have hc : (1:K[X]).coeff 1 = 0 := by simp [coeff_one]
  exact ⟨s.same.1,s.same.2.1,ha,coeff_eq_zero_of_natDegree_lt (by omega),trivial,trivial,
    coeff_eq_zero_of_natDegree_lt (by omega),hc,hc⟩

theorem Feasible.caseC (s : Feasible A B 1 1) (da : A.natDegree ≤ 1) (hb : B.coeff 3 = 1) :
    False := by
  have hz (i : ℕ) (hi : 1 < i) := coeff_eq_zero_of_natDegree_lt (da.trans_lt hi)
  apply excludeC (e := ⟨A.coeff 1,0,fun _ => 0⟩) _ s
  simp only [Chart.fits,chartC,Check.Lanes.Form.eval_fst]
  repeat rw [Check.Lanes.Form.eval_ofNat]
  repeat rw [Nat.cast_zero]
  repeat rw [Nat.cast_one]
  have hc : (1:K[X]).coeff 1 = 0 := by simp [coeff_one]
  exact ⟨trivial,hz 2 (by decide),hz 3 (by decide),hz 4 (by decide),s.same.1.symm,
    s.same.2.1.symm.trans (hz 2 (by decide)),hb,hc,hc⟩

variable [IsAlgClosed K]

theorem Feasible.exclude (s : Feasible A B E D) : False := by
  obtain ⟨rfl,rfl⟩ := s.constant_factors
  have h := s.same.2.2
  have := s.df
  have := s.dg
  by_cases hb : B.natDegree ≤ 2
  · rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < 3 by omega)] at h
    obtain ⟨d,hd,he⟩ := scale_cube h
    have t := s.stretch hd
    rw [map_one] at t
    rw [← coeff_dilate] at he
    by_cases hz : B.natDegree ≤ 0
    · exact t.caseA ((dilate_degree B d).trans hz) he
    exact t.caseB ((dilate_degree A d).trans (by omega)) ((dilate_degree B d).trans hb) he
  have da : A.natDegree ≤ 1 := by omega
  rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < 3 by omega),ne_comm] at h
  obtain ⟨d,hd,he⟩ := scale_cube h
  have t := s.stretch hd
  rw [map_one] at t
  rw [← coeff_dilate] at he
  exact t.caseC ((dilate_degree A d).trans da) he

theorem Special.exclude (h : Special f g L c) : False := by
  obtain ⟨_,_,_,_,s⟩ := h.feasible
  exact s.exclude

end J2.Octuple380
