module

public import J2.GD.Terminal
public import J2.GD.Jet.Truncate
public import Mathlib.Tactic.ComputeDegree

/-! # The sixth square-root coefficient of an elevenfold angle -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial GD

variable {K : Type*} [Field K] {f g S M U B R : K[X]}

theorem short_zero {n : ℕ} (hd : f.natDegree < n) (hv : X^n ∣ f) : f = 0 := by
  by_contra hn
  have := natDegree_le_of_dvd hv hn
  rw [natDegree_X_pow] at this
  omega

theorem degree_tail {n m : ℕ} (hd : f.natDegree ≤ n+m) (he : f = X^n*g) :
    g.natDegree ≤ m := by
  by_cases hg : g = 0
  · simp [hg]
  rw [he,natDegree_X_pow_mul _ hg] at hd
  omega

variable [CharZero K]

private theorem close (hs : S.eval 0 = 1) (ds : S.natDegree ≤ 5) (dm : M.natDegree = 4)
    (du : U.natDegree ≤ 2) (db : B.natDegree ≤ 1)
    (hb : 4*S*U-3*M^2 = X^7*B) (he : X^6 ∣ 2*S^2*B+M^3) : False := by
  have hm : M ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < M.natDegree)
  have hq : 18*M*B+16*U^2 = 0 := by
    apply short_zero (n := 6) (by compute_degree; omega)
    apply (xpow_cancel (f := S^2) (by simp [hs])).mp
    obtain ⟨W,hw⟩ := he
    refine ⟨9*M*W+X*B*(4*S*U+3*M^2),?_⟩
    linear_combination 9*M*hw+(4*S*U+3*M^2)*hb
  have hb' : B ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_add] at hq
    have hu := eq_zero_of_pow_eq_zero (mul_eq_zero.mp hq |>.resolve_left (by norm_num))
    rw [hz,hu,mul_zero,zero_sub,mul_zero] at hb
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hm)) hb
  have h₀ : (18*M*B).natDegree ≤ 4 := by
    rw [eq_neg_of_add_eq_zero_left hq,natDegree_neg]
    compute_degree
    omega
  rw [natDegree_mul (mul_ne_zero (by norm_num) hm) hb',natDegree_mul (by norm_num) hm,
    natDegree_ofNat,dm] at h₀
  have d₀ : B.natDegree = 0 := by omega
  have h₁ := eq_C_of_natDegree_eq_zero d₀
  have h₂ : B.eval 0 ≠ 0 := by
    intro hz
    rw [← coeff_zero_eq_eval_zero] at hz
    exact hb' (h₁.trans (by rw [hz,map_zero]))
  have hh : X^7 ∣ U*(432*B^2*S-256*U^3) := by
    refine ⟨108*B^3,?_⟩
    linear_combination 108*B^2*hb+(18*M*B-16*U^2)*hq
  have hu : U ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hq
    exact mul_ne_zero (mul_ne_zero (by norm_num) hm) hb' hq
  by_cases hz : U.eval 0 = 0
  · rw [mul_comm] at hh
    exact hu (short_zero (by omega : U.natDegree < 7) ((xpow_cancel (by simp [hz,hs,h₂])).mp hh))
  have h₃ := short_zero (show (432*B^2*S-256*U^3).natDegree < 7 by compute_degree; omega)
    ((xpow_cancel hz).mp hh)
  have h₄ : (16*U^2).natDegree = 4 := by
    rw [eq_neg_of_add_eq_zero_right hq,natDegree_neg,
      natDegree_mul (mul_ne_zero (by norm_num) hm) hb',natDegree_mul (by norm_num) hm,natDegree_ofNat,dm,d₀]
  rw [natDegree_mul (by norm_num) (pow_ne_zero _ hu),natDegree_ofNat,natDegree_pow] at h₄
  have h₅ : (256*U^3).natDegree ≤ 5 := by
    rw [← sub_eq_zero.mp h₃]
    compute_degree
    omega
  rw [natDegree_mul (by norm_num) (pow_ne_zero _ hu),natDegree_ofNat,natDegree_pow] at h₅
  omega

private theorem tail (hs : S.eval 0 = 1) (ds : S.natDegree ≤ 5)
    (dm : M.natDegree = 4) (du : U.natDegree ≤ 2)
    (he : X^13 ∣ S^2*(4*S*U-3*M^2)+X^7*(6*S*M*U-4*M^3+X^7*U^2)) : False := by
  obtain ⟨W,hw⟩ := he
  have h₀ : X^7 ∣ 4*S*U-3*M^2 := by
    apply (xpow_cancel (f := S^2) (by simp [hs])).mp
    refine ⟨X^6*W-(6*S*M*U-4*M^3+X^7*U^2),?_⟩
    linear_combination hw
  obtain ⟨B,hb⟩ := h₀
  have db := degree_tail (m := 1) (by compute_degree; omega) hb
  rw [hb,← mul_assoc, mul_comm (S^2),mul_assoc,← mul_add,
    show (13:ℕ) = 7+6 from rfl,pow_add,mul_assoc (X^7)] at hw
  have ha := mul_left_cancel₀ (pow_ne_zero 7 X_ne_zero) hw
  apply close hs ds dm du db hb
  refine ⟨2*W-X*(3*M*B+2*U^2),?_⟩
  linear_combination 2*ha-3*M*hb

theorem sixth (df : f.natDegree = 11) (dg : g.natDegree ≤ 16)
    (hj : Jet 3 2 27 f g) (ht : Jet 1 2 7 f S) (ds : S.natDegree < 7) :
    S.coeff 6 ≠ 0 := by
  intro hz
  have ds' : S.natDegree ≤ 5 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    by_cases he : i = 6
    · rwa [he]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨M,hm⟩ := dvd_neg.mpr (show X^7 ∣ S^2-f by simpa using ht.agree)
  rw [neg_sub] at hm
  have dm : M.natDegree = 4 := by
    have hh := natDegree_sub_eq_left_of_natDegree_lt
      (show (S^2).natDegree < f.natDegree by rw [natDegree_pow]; omega)
    rw [hm] at hh
    have hn : M ≠ 0 := fun he => (by rw [he,mul_zero,natDegree_zero] at hh; omega)
    rw [natDegree_X_pow_mul _ hn] at hh
    omega
  have hf : f = S^2+X^7*M := by linear_combination hm
  obtain ⟨T,hT⟩ := hj.agree
  rw [hf] at hT
  have hd : X^14 ∣ 2*g-2*S^3-3*S*(X^7*M) := by
    apply (xpow_cancel (f := 2*g+2*S^3+3*S*(X^7*M)) (by simp [hj.value,ht.value])).mp
    refine ⟨4*X^13*T+3*S^2*M^2+4*X^7*M^3,?_⟩
    linear_combination 4*hT
  obtain ⟨U,hu⟩ := hd
  have du := degree_tail (m := 2) (by compute_degree; omega) hu
  apply tail ht.value ds' dm du
  refine ⟨4*T,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 14 (X_ne_zero (R := K)))
  linear_combination 4*hT-(2*g+2*S^3+3*S*(X^7*M)+X^14*U)*hu

theorem residue {A B : K[X]} {u L : K} (h : EndForm 2 3 11 2 A B u L) (hl : L ≠ 0)
    (hr : R.degree < ↑(22:ℕ)) (hv : R.coeff 21 = 0) (hd : A ∣ B-R) : False := by
  obtain ⟨f,g,ht⟩ := h.compress (q := 27) hl (by decide) (by decide) (by decide) rfl
  have hf := ht.small.low
  have hg := ht.large.low
  obtain ⟨a,ha,he⟩ := ht.bracket
  have hc := theta_le 3 2 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hc
  obtain ⟨S,hs,ds⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 7) ht.jet.base
  apply sixth (by omega : f.natDegree = 11) (by omega) ht.jet hs ds
  exact ht.missing (d := 6) (j := 1) (w := 0) (p := 1) (by decide) (by decide) (by decide)
    rfl rfl hr hv (by simpa) hs

end J2.Mother26
