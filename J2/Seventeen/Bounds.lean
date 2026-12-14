module

public import J2.GD.Jet.CubicGap
public import J2.GD.Jet.Truncate
public import J2.GD.Jet.Linear
public import J2.GD.Terminal

/-! # The two short remainder windows in a compressed seventeenfold angle -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K]
    {A B f g s S M U Z : Polynomial K} {u L : K} {q : ℕ}

structure Pair (f g : K[X]) : Prop where
  jet : Jet 3 2 28 f g
  first : f.natDegree = 11
  second : g.natDegree = 17

theorem pair (h : Terminal 2 3 17 3 28 A B f g u L) : Pair f g := by
  obtain ⟨a,ha,he⟩ := h.bracket
  have hx := theta_le 3 2 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hx
  have hf := h.small.low
  have hg := h.large.low
  exact ⟨h.jet,by omega,by omega⟩

structure Gap (f g S M U Z : K[X]) (q : ℕ) : Prop where
  base : S.eval 0 = 1
  small : S.natDegree + 2 ≤ q
  change : M.natDegree ≤ 4
  tail : U.natDegree + q ≤ 10
  error : Z.natDegree + q ≤ 8
  first : f = S^2+X^q*M
  second : 8*g = 8*S^3+12*S*X^q*M+3*(X^q)^2*U
  third : M^2-S*U = X^q*Z
  fourth : X^(28-3*q) ∣ U^2-6*M*Z

theorem Pair.gap (p : Pair f g) (hs : Jet 1 2 q f S)
    (hl : S.natDegree + 2 ≤ q) (hq : 7 ≤ q) (ht : q ≤ 8) :
    ∃ M U Z, Gap f g S M U Z q := by
  obtain ⟨M,hm⟩ := (show X^q ∣ f-S^2 by
    rw [← neg_sub]
    simpa only [pow_one] using dvd_neg.mpr hs.agree)
  have ha := sub_eq_iff_eq_add'.mp hm
  have hb : M.natDegree ≤ 4 := by
    by_cases h : M = 0
    · simp [h]
    have h₁ := natDegree_sub_le f (S^2)
    rw [hm,natDegree_X_pow_mul _ h,p.first,natDegree_pow] at h₁
    omega
  have hj : Jet 3 2 (3*q+(28-3*q)) f g := by
    rw [show 3*q+(28-3*q) = 28 by omega]
    exact p.jet
  obtain ⟨U,hu⟩ := hj.cubic_tail hs.value (by omega) ha
  obtain ⟨Z,hz,he⟩ := hj.cubic_gap hs.value (by omega) ha hu
  have hd : U.natDegree + q ≤ 10 := by
    by_cases h : U = 0
    · rw [h,natDegree_zero]; omega
    have h₁ : (8*g-(8*S^3+12*S*X^q*M)).natDegree ≤ q+10 := by
      apply (natDegree_sub_le ..).trans
      refine max_le (natDegree_mul_le.trans ?_) ((natDegree_add_le ..).trans
        (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
      · rw [natDegree_ofNat,p.second]; omega
      · rw [natDegree_ofNat,natDegree_pow]; omega
      · refine (Nat.add_le_add natDegree_mul_le le_rfl).trans ?_
        have h₂ : (12*S).natDegree ≤ S.natDegree := by
          simpa only [natDegree_ofNat,zero_add] using
            (natDegree_mul_le (p := 12) (q := S))
        rw [natDegree_X_pow]
        omega
    rw [show 8*g-(8*S^3+12*S*X^q*M) = 3*((X^q)^2*U) by linear_combination hu,
      natDegree_mul (by norm_num) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero q X_ne_zero)) h),
      natDegree_ofNat,natDegree_mul (pow_ne_zero _ (pow_ne_zero q X_ne_zero)) h,
      natDegree_pow,natDegree_X_pow] at h₁
    omega
  refine ⟨M,U,Z,hs.value,hl,hb,hd,?_,ha,hu,hz,he⟩
  by_cases h : Z = 0
  · rw [h,natDegree_zero]; omega
  have h₁ := (natDegree_sub_le (M^2) (S*U)).trans (max_le_max le_rfl natDegree_mul_le)
  rw [hz,natDegree_X_pow_mul _ h,natDegree_pow] at h₁
  omega

theorem Pair.cut (p : Pair f g) (h : Jet 1 2 q f s) (hq : 7 ≤ q) (ht : q ≤ 8)
    (hz : s.coeff (q-1) = 0) :
    ∃ S M U Z, Gap f g S M U Z q ∧ Jet 1 2 q f S := by
  obtain ⟨S,hs,hd⟩ := jet_truncate 1 (by decide : 0 < 2) (by omega : 0 < q) p.jet.base
  have ha : S.natDegree + 2 ≤ q := by
    by_contra h₀
    have he : S.natDegree = q-1 := by omega
    have hn : S ≠ 0 := by intro e; simpa [e] using hs.value
    apply leadingCoeff_ne_zero.mpr hn
    rw [← coeff_natDegree,he,hs.unique h _ (by omega),hz]
  obtain ⟨M,U,Z,g⟩ := p.gap hs ha hq ht
  exact ⟨S,M,U,Z,g,hs⟩

end J2.Seventeen
