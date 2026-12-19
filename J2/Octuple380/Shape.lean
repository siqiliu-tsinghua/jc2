module

public import J2.Octuple380.ChartD
public import J2.Octuple380.ChartE
public import J2.Octuple380.ChartEb

/-! # Degree patterns with a nonconstant seventh-power factor -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD Test
local notation "σ" => Good.dilate

theorem nonconstant (h : f.coeff 0 = 1) (hf : f ≠ 1) : 1 ≤ f.natDegree :=
  Nat.one_le_iff_ne_zero.mpr (fun he => hf (normalized h he.le))

theorem linear_coeff (h : f.coeff 0 = 1) (hf : f ≠ 1) (df : f.natDegree ≤ 1) :
    f.coeff 1 ≠ 0 := by
  intro hz
  exact hf (normalized h (Nat.le_of_lt_succ (degree_drop df hz (by decide))))

theorem Feasible.one (s : Feasible A B E D) :
    A.coeff 1+5*D.coeff 1 = B.coeff 1+3*E.coeff 1 := by
  have he := s.matching.coeff (by decide : 1 < 3)
  rw [show D^5=D*D*(D*D)*D by ring,show E^3=E*E*E by ring] at he
  simp only [read1,read0,s.a0,s.b0,s.d0,s.e0] at he
  linear_combination he

theorem Feasible.two (s : Feasible A B E D) :
    A.coeff 2+5*A.coeff 1*D.coeff 1+10*D.coeff 1^2 =
      B.coeff 2+3*B.coeff 1*E.coeff 1+3*E.coeff 1^2 := by
  have he := s.matching.coeff (by decide : 2 < 3)
  have := s.df
  have := s.dg
  have hz := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 2 by omega)
  have hw := coeff_eq_zero_of_natDegree_lt (show E.natDegree < 2 by omega)
  rw [show D^5=D*D*(D*D)*D by ring,show E^3=E*E*E by ring] at he
  simp only [read2,read1,read0,s.a0,s.b0,s.d0,s.e0,hz,hw] at he
  linear_combination he

theorem scale_first (hf : f.coeff 1 ≠ 0) :
    (σ (f.coeff 1)⁻¹ f).coeff 1 = 1 := by rw [coeff_dilate,pow_one,mul_inv_cancel₀ hf]

theorem scale_cube [IsAlgClosed K] (ha : a ≠ 0) : ∃ d : K, d ≠ 0 ∧ a*d^3 = 1 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (by decide : 0 < 3)
  have hh : a*d^3 = 1 := by rw [hd,mul_inv_cancel₀ ha]
  exact ⟨d,by rintro rfl; simp at hh,hh⟩

variable [CharP K 7]

theorem Feasible.bigD (s : Feasible A B E D) (hd : D.coeff 1 = 1) : False := by
  have df := s.df
  have dd : 1 ≤ D.natDegree := le_natDegree_of_ne_zero (hd.trans_ne one_ne_zero)
  have da : A.natDegree ≤ 0 := by omega
  have db : B.natDegree ≤ 1 := by omega
  have hz (i : ℕ) (hi : 0 < i) := coeff_eq_zero_of_natDegree_lt (da.trans_lt hi)
  have hb (i : ℕ) (hi : 1 < i) := coeff_eq_zero_of_natDegree_lt (db.trans_lt hi)
  have h := s.one
  rw [hd,hz 1 (by decide)] at h
  apply excludeD (e := ⟨0,E.coeff 1,fun _ => 0⟩) _ s
  simp only [Chart.fits,chartD,Check.Lanes.Form.eval_snd,Check.Lanes.Form.eval_sub,
    Check.Lanes.Form.eval_mul]
  repeat rw [Check.Lanes.Form.eval_ofNat]
  repeat rw [Nat.cast_zero]
  repeat rw [Nat.cast_one]
  exact ⟨hz 1 (by decide),hz 2 (by decide),hz 3 (by decide),hz 4 (by decide),
    by linear_combination -h,hb 2 (by decide),hb 3 (by decide),trivial,hd⟩

theorem Feasible.bigE (s : Feasible A B E D) (he : E.coeff 1 = 1) (hd : D.coeff 1 = 0) :
    False := by
  have dg := s.dg
  have de : 1 ≤ E.natDegree := le_natDegree_of_ne_zero (he.trans_ne one_ne_zero)
  have h₁ := s.one
  have h₂ := s.two
  rw [hd,he] at h₁ h₂
  have db : B.natDegree ≤ 1 := by omega
  have hb (i : ℕ) (hi : 1 < i) := coeff_eq_zero_of_natDegree_lt (db.trans_lt hi)
  rw [hb 2 (by decide)] at h₂
  by_cases h : B.natDegree = 0
  · have hz := coeff_eq_zero_of_natDegree_lt (show B.natDegree < 1 by omega)
    rw [hz] at h₁ h₂
    apply excludeE (e := ⟨A.coeff 3-1,A.coeff 4,fun _ => 0⟩) _ s
    simp only [Chart.fits,chartE,Check.Lanes.Form.eval_snd,Check.Lanes.Form.eval_fst,
      Check.Lanes.Form.eval_add]
    repeat rw [Check.Lanes.Form.eval_ofNat]
    repeat rw [Nat.cast_zero]
    repeat rw [Nat.cast_one]
    exact ⟨by linear_combination h₁,by linear_combination h₂,by ring,trivial,
      hz,hb 2 (by decide),hb 3 (by decide),he,hd⟩
  have ha (i : ℕ) (hi : 2 < i) :=
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)
  apply excludeEb (e := ⟨B.coeff 1,0,fun _ => 0⟩) _ s
  simp only [Chart.fits,chartEb,Check.Lanes.Form.eval_fst,Check.Lanes.Form.eval_add,
    Check.Lanes.Form.eval_mul]
  repeat rw [Check.Lanes.Form.eval_ofNat]
  repeat rw [Nat.cast_zero]
  repeat rw [Nat.cast_one]
  exact ⟨by linear_combination h₁,by linear_combination h₂,ha 3 (by decide),ha 4 (by decide),
    trivial,hb 2 (by decide),hb 3 (by decide),he,hd⟩

theorem Feasible.constant_factors (s : Feasible A B E D) : E = 1 ∧ D = 1 := by
  have := s.df
  have := s.dg
  have hd : D = 1 := by
    by_contra h
    have hz := linear_coeff s.d0 h (by omega)
    exact (s.stretch (inv_ne_zero hz)).bigD (scale_first hz)
  refine ⟨?_,hd⟩
  by_contra h
  have hz := linear_coeff s.e0 h (by omega)
  exact (s.stretch (inv_ne_zero hz)).bigE (scale_first hz) (by simp [hd,coeff_one])

end J2.Octuple380
