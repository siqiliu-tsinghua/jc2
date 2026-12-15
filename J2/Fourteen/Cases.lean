module

public import J2.Fourteen.Gap

/-! # The three possible leading factors at five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K E R : Type*} [Field K] [Field E] [CommRing R]
    {f g l : K[X]} {a b c d t u v J : K} {i j n : ℕ}

variable [CharP K 5]

theorem solve_four (a b : K) :
    (sparse a b^4).coeff 15 = 4*a^3+12*a*b ∧
    (sparse a b^4).coeff 20 = (a^2+b)^2 ∧ (sparse a b^4).coeff 40 = b^4 := by
  have he : sparse a b^4 =
      1 + C (4*a)*X^5 + C (6*a^2+4*b)*X^10 + C (4*a^3+12*a*b)*X^15 +
      C (a^4+12*a^2*b+6*b^2)*X^20 + C (4*a^3*b+12*a*b^2)*X^25 +
      C (6*a^2*b^2+4*b^3)*X^30 + C (4*a*b^3)*X^35 + C (b^4)*X^40 := by
    simp only [sparse,map_pow,map_ofNat,map_mul,map_add]
    ring
  rw [he]
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_one]
  norm_num
  linear_combination (2*a^2*b+b^2)*five K

omit [CharP K 5] in
theorem tiny {p q : K[X]} (ha : Agree 50 p q)
    (hp : p.natDegree < 50) (hq : q.natDegree < 50) : p = q := by
  ext i
  rcases lt_or_ge i 50 with hi|hi
  · exact ha.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le hi),
    coeff_eq_zero_of_natDegree_lt (hq.trans_le hi)]

def bar (a : K) : K[X] := 1+C a*X^5

omit [CharP K 5] in
theorem bar_le (a : K) : (bar a).natDegree ≤ 5 := by
  apply (natDegree_add_le ..).trans
  rw [natDegree_one]
  exact max_le (by decide) ((natDegree_C_mul_le ..).trans (natDegree_X_pow _).le)

theorem bar_pow (a : K) : bar a^5 = 1+C (a^5)*X^25 := by
  rw [bar,add_pow_char _ _ 5,one_pow,mul_pow,← map_pow,← pow_mul]

theorem Digits.constraints (h : Digits f g l c) (ha : g = sparse a b)
    (hd : (l*g^21).coeff 25 = d) :
    d*(a^2+b)^2 = 0 ∧ b^4+d*(4*a^3+12*a*b) = 0 := by
  have h₁ := h.low.coeff (by decide : 45 < 50)
  have h₂ := h.low.coeff (by decide : 40 < 50)
  have hg : (g^4).natDegree ≤ 40 := by
    rw [natDegree_pow]
    apply Nat.mul_le_mul_left 4 (show g.natDegree ≤ 10 by
      rw [ha,sparse]
      apply (natDegree_add_le ..).trans
      refine max_le ((natDegree_add_le ..).trans (max_le (by simp) ?_)) ?_
      · exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow _).le.trans (by decide))
      exact (natDegree_C_mul_le ..).trans (natDegree_X_pow _).le)
  rw [coeff_eq_zero_of_natDegree_lt (h.ld.trans_lt (by decide)),hd,unit,add_mul,one_mul,
    coeff_add,coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by decide)),
    mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide),zero_add,ha,
    show 45-25 = 20 by decide,(solve_four a b).2.1] at h₁
  rw [coeff_eq_zero_of_natDegree_lt (h.ld.trans_lt (by decide)),hd,unit,add_mul,one_mul,coeff_add,
    mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide),ha,show 40-25 = 15 by decide,
    (solve_four a b).2.2,(solve_four a b).1] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

/-- The degree restriction on the primitive detects a repeated root even
though differentiation of the denominator alone loses its multiplicities. -/
theorem Digits.split (h : Digits f g l c) (hd : (l*g^21).coeff 25 = d) :
    (g = 1 ∧ l = unit d) ∨
    (∃ a : K, a ≠ 0 ∧ d = 0 ∧ g = bar a ∧ l = bar a^4) ∨
    (∃ a : K, a ≠ 0 ∧ d = -(a^5) ∧ g = bar a^2 ∧ l = bar a^3) := by
  obtain ⟨a,b,hg⟩ : ∃ a b, g = sparse a b := ⟨_,_,h.sparse⟩
  have hh := h.low
  rw [hd] at hh
  obtain ⟨h₁,h₂⟩ := h.constraints hg hd
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using h₂
    have hu : g = 1 := by simp [hg,hb,sparse]
    rw [hu,one_pow,mul_one] at hh
    refine .inl ⟨hu,tiny hh (h.ld.trans_lt (by decide)) ?_⟩
    apply (natDegree_add_le ..).trans_lt
    exact max_lt (by simp) ((natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow]; decide))
  by_cases hz : d = 0
  · have hb : b = 0 := by simpa [hz] using h₂
    have hu : g = bar a := by simp [hg,hb,sparse,bar]
    rw [hz,unit,map_zero,zero_mul,add_zero,one_mul,hu] at hh
    refine .inr (.inl ⟨a,ha,hz,hu,tiny hh (h.ld.trans_lt (by decide)) ?_⟩)
    rw [natDegree_pow]; have := bar_le a; omega
  have hb : b = -(a^2) := eq_neg_of_add_eq_zero_left
    (by simpa [add_comm] using ((mul_eq_zero.mp h₁).resolve_left hz))
  subst b
  let e := 3*a
  have he : e ≠ 0 := mul_ne_zero (by
    simpa using Good.natCast_nonzero (K := K) (p := 5) (by decide : 0 < 3) (by decide)) ha
  have hd' : d = -(e^5) := by
    apply mul_left_cancel₀ (mul_ne_zero (by
      simpa using Good.natCast_nonzero (K := K) (p := 5) (by decide : 0 < 2) (by decide) : (2:K) ≠ 0) (pow_ne_zero 3 ha))
    unfold e
    linear_combination h₂+(97*a^8+2*d*a^3)*five K
  have hu : g = bar e^2 := by
    rw [hg,sparse,bar,sq]
    unfold e
    simp only [map_neg,map_mul,map_ofNat]
    have hh₅ : (5:K[X]) = 0 := by simpa using CharP.cast_eq_zero K[X] 5
    linear_combination -(C a*X^5+2*C a^2*X^10)*hh₅
  refine .inr (.inr ⟨e,he,hd',hu,?_⟩)
  apply tiny (q := bar e^3) _ (h.ld.trans_lt (by decide))
  · rw [natDegree_pow]; have := bar_le e; omega
  apply hh.trans
  rw [hu,hd',unit,map_neg,← pow_mul,show 2*4 = 5+3 by decide,pow_add,bar_pow]
  unfold Agree
  refine ⟨-(C (e^5)^2*bar e^3),?_⟩
  ring

end J2.Fourteen
