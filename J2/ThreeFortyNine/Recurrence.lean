module

public import J2.Minors.RankOne
public import J2.Fifteen37.Four

/-! # The first five principal minors on the crossing with D = B = 23 -/

@[expose] public section
noncomputable section
namespace J2.ThreeFortyNine.Fifteen
open Polynomial Minors Fifteen37

variable {K : Type*} [Field K] {M : ℕ → K[X]} {μ L : ℕ → K} {z : K}
    {j i d : ℕ}

structure Ceiling (M : ℕ → K[X]) : Prop where
  first : (M 0).natDegree ≤ 24
  second : (principal M 2).natDegree ≤ 50
  third : (principal M 3).natDegree ≤ 78
  fourth : (principal M 4).natDegree ≤ 108
  fifth : (principal M 5).natDegree ≤ 140

/-- The fivefold root z can first contribute at index 28. At its first
nonzero index it contributes only the constant Taylor coefficient. -/
structure Values (M : ℕ → K[X]) (μ L : ℕ → K) (z : K) : Prop where
  ne : z ≠ 0
  small : ∀ i < 28, L i = 0
  read : ∀ i ≤ 30, (∀ n < i, L n = 0) → ∀ j ≤ 5, 2*i ≤ 3*(16+j) →
    (M j).coeff i = (if 2*i = 3*(16+j) then μ (j/2) else 0) + z^j*L i

theorem Values.initial (h : Values M μ L z) (hj : j ≤ 5) (hd : d ≤ 28)
    (hi : 2*d ≤ 3*(16+j)+1) : X^d ∣ M j := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [h.read n (by omega) (fun i hi => h.small _ (by omega)) j hj (by omega),
    ite_eq_right (by omega),h.small _ (by omega),mul_zero,add_zero]

private theorem zero_of_order {f : K[X]} (h : X^d ∣ f) (hd : f.natDegree < d) :
    f = 0 := by
  by_contra hn
  have := natDegree_le_of_dvd h hn
  rw [natDegree_X_pow] at this
  omega

theorem Ceiling.zero (h : Ceiling M) (hs : Values M μ L z) (he : M 0 = 0) :
    M 2 = 0 := by
  have hd := h.second
  have h₂ : principal M 2 = -(M 1)^2 := by
    norm_num [principal,Matrix.det_fin_two,block,he,pow_two]
  rw [h₂,natDegree_neg,natDegree_pow] at hd
  have h₁ := zero_of_order (hs.initial (j := 1) (d := 26)
    (by decide) (by decide) (by decide)) (by omega)
  have he' : principal M 3 = -(M 2)^3 := by
    norm_num [principal,Matrix.det_fin_three,block,he,h₁]
    ring
  have ht := h.third
  rw [he',natDegree_neg,natDegree_pow] at ht
  exact zero_of_order (hs.initial (by decide) (by decide : 27 ≤ 28) (by decide)) (by omega)

private theorem firstRatio (h : Ceiling M)
    (h₀ : X^24 ∣ M 0) (hne : M 0 ≠ 0) (h₁ : X^26 ∣ M 1) :
    ∃ t : K[X], X^2 ∣ t ∧ M 1 = M 0*t := by
  have he : M 0 = X^24*C ((M 0).coeff 24) := by
    rw [mul_comm,C_mul_X_pow_eq_monomial]
    ext i
    rw [coeff_monomial]
    split
    · subst i; rfl
    have := h.first
    rcases lt_or_ge i 24 with hi|hi
    · exact X_pow_dvd_iff.mp h₀ i hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hn : (M 0).coeff 24 ≠ 0 := by intro hh; simp [hh] at he; exact hne he
  obtain ⟨q,hq⟩ := h₁
  refine ⟨X^2*(C ((M 0).coeff 24)⁻¹*q),dvd_mul_right _ _,?_⟩
  conv_rhs => lhs; rw [he]
  rw [hq,show 26 = 24+2 from rfl,pow_add]
  have hC : C ((M 0).coeff 24)*C ((M 0).coeff 24)⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel₀ hn,map_one]
  linear_combination -X^24*X^2*q*hC

private theorem progression {t : K[X]} (h₀ : X^24 ∣ M 0) (ht : X^2 ∣ t) (j : ℕ) :
    X^(24+2*j) ∣ M 0*t^j := by
  rw [pow_add,pow_mul]
  exact mul_dvd_mul h₀ (pow_dvd_pow_of_dvd ht _)

theorem Ceiling.exclude (h : Ceiling M) (hs : Values M μ L z) (hm : minorAt μ 0 ≠ 0) :
    False := by
  have h₀ := hs.initial (j := 0) (d := 24) (by decide) (by decide) (by decide)
  have h₁ := hs.initial (j := 1) (d := 26) (by decide) (by decide) (by decide)
  have h₂ := hs.initial (j := 2) (d := 27) (by decide) (by decide) (by decide)
  have h₃ := hs.initial (j := 3) (d := 28) (by decide) (by decide) (by decide)
  have e₀ : (M 0).coeff 24 = μ 0 := by
    rw [hs.read 24 (by decide) (fun i hi => hs.small _ (by omega)) 0 (by decide) (by decide),
      ite_eq_left rfl,hs.small _ (by decide),mul_zero,add_zero]
  have e₂ : (M 2).coeff 27 = μ 1 := by
    rw [hs.read 27 (by decide) (fun i hi => hs.small _ (by omega)) 2 (by decide) (by decide),
      ite_eq_left rfl,hs.small _ (by decide),mul_zero,add_zero]
  by_cases ha : M 0 = 0
  · apply hm
    norm_num [minorAt,← e₀,← e₂,ha,h.zero hs ha]
  obtain ⟨t,ht,he⟩ := firstRatio h h₀ ha h₁
  have hp := progression h₀ ht
  have hprev (j : ℕ) (hj : j < 2) : M j = M 0*t^j := by
    interval_cases j <;> simp [he]
  have h2 : M 2 = M 0*t^2 := principal_step (n := 1) ha hprev
    (lt_of_le_of_lt h.second (by decide)) h₀
    (dvd_sub h₂ ((pow_dvd_pow X (by decide)).trans (hp 2)))
  have h3 : M 3 = M 0*t^3 := principal_step (n := 2) ha
    (fun j hj => by rcases (show j < 2 ∨ j = 2 by omega) with h|rfl; exact hprev j h; exact h2)
    (lt_of_le_of_lt h.third (by decide)) h₀
    (dvd_sub h₃ ((pow_dvd_pow X (by decide)).trans (hp 3)))
  have hm' (j i : ℕ) (he : M j = M 0*t^j) (hi : i < 24+2*j) : (M j).coeff i = 0 := by
    rw [he]; exact X_pow_dvd_iff.mp (hp j) i hi
  have μ₁ : μ 1 = 0 := e₂.symm.trans (hm' 2 27 h2 (by decide))
  have extend (j i : ℕ) (hj : j ≤ 5) (hi : i ≤ 30) (he : M j = M 0*t^j)
      (hd : 2*i < 3*(16+j)) (hl : ∀ n < i, L n = 0) : ∀ n < i+1, L n = 0 := by
    intro n hn
    rcases (show n < i ∨ n = i by omega) with hu|rfl
    · exact hl n hu
    have hh := hm' j n he (by omega)
    rw [hs.read _ hi hl _ hj hd.le,ite_eq_right hd.ne,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs.ne)
  have l29 := extend 3 28 (by decide) (by decide) h3 (by decide) hs.small
  have h₄ : X^29 ∣ M 4 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [hs.read i (by omega) (fun n hn => l29 _ (by omega)) _ (by decide) (by omega),
      ite_eq_right (by omega),l29 i hi,mul_zero,add_zero]
  have h4 : M 4 = M 0*t^4 := principal_step (n := 3) ha (fun j hj => by
      rcases (show j < 2 ∨ j = 2 ∨ j = 3 by omega) with h|rfl|rfl
      · exact hprev j h
      · exact h2
      · exact h3)
    (lt_of_le_of_lt h.fourth (by decide)) h₀
    (dvd_sub h₄ ((pow_dvd_pow X (by decide)).trans (hp 4)))
  have l30 := extend 4 29 (by decide) (by decide) h4 (by decide) l29
  have h₅ : X^30 ∣ M 5 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [hs.read i (by omega) (fun n hn => l30 _ (by omega)) _ (by decide) (by omega),
      ite_eq_right (by omega),l30 i hi,mul_zero,add_zero]
  have h5 : M 5 = M 0*t^5 := principal_step (n := 4) ha (fun j hj => by
      rcases (show j < 2 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with h|rfl|rfl|rfl
      · exact hprev j h
      · exact h2
      · exact h3
      · exact h4)
    (lt_of_le_of_lt h.fifth (by decide)) h₀
    (dvd_sub h₅ ((pow_dvd_pow X (by decide)).trans (hp 5)))
  have l31 := extend 5 30 (by decide) (by decide) h5 (by decide) l30
  have μ₂ := hm' 4 30 h4 (by decide)
  rw [hs.read 30 (by decide) l30 4 (by decide) (by decide),ite_eq_left rfl,
    l31 30 (by decide),mul_zero,add_zero] at μ₂
  change μ 2 = 0 at μ₂
  exact hm (by norm_num [minorAt,μ₁,μ₂])

end J2.ThreeFortyNine.Fifteen
