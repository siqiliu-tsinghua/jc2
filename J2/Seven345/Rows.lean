module

public import J2.Seven345.Reflected

/-! # Eliminating the common translation from the next two rows -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Residue Poles Moment SevenPair TwoTwentyEight

variable {K : Type*} [Field K] {P Q A B : Plane K} {f a b c d G : K[X]} {J z ε u v : K}

theorem reflect_extend (h : a.natDegree ≤ 30) : reflect 48 a = X^18*reflect 30 a := by
  have he := Polynomial.reflect_mul (1:K[X]) a (show (1:K[X]).natDegree ≤ 18 by simp) h
  rw [one_mul,Polynomial.reflect_one] at he
  exact he

theorem next_row (ha : a.natDegree ≤ 30) (hb : b.natDegree ≤ 30)
    (hd : d.natDegree ≤ 48) (he : C u*c = C v*a)
    (hp : X^30 ∣ reflect 30 b+G*reflect 30 a)
    (hq : X^48 ∣ reflect 48 d+G*reflect 48 c) :
    (C u*d-C v*b).natDegree ≤ 0 := by
  have hw := congrArg (Polynomial.reflect 48) he
  rw [reflect_C_mul,reflect_C_mul,reflect_extend ha] at hw
  have hl : X^48 ∣ X^18*(reflect 30 b+G*reflect 30 a) := by
    rw [show 48 = 18+30 by decide,pow_add]
    exact mul_dvd_mul (dvd_refl _) hp
  apply reflected_bound (m := 48) (n := 48)
    ((natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hd)
      ((natDegree_C_mul_le ..).trans (hb.trans (by decide)))))
  rw [reflect_sub,reflect_C_mul,reflect_C_mul,reflect_extend hb]
  convert dvd_sub (dvd_mul_of_dvd_right hq (C u)) (dvd_mul_of_dvd_right hl (C v)) using 1
  linear_combination -G*hw

theorem constant_factor (h : span K^3 ∣ f) (hd : f.natDegree ≤ 6) :
    ∃ u : K, f = span K^3*C u := by
  obtain ⟨g,rfl⟩ := h
  have hg := SevenPair.numerator (k := 0) hd
  exact ⟨_,congrArg (span K^3*·) (eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0))⟩

theorem value_zero (z ε : K) (A : Plane K) (i : ℕ) :
    entry (atPoint z ε A) i 0 = (coeffX A i).eval z := by
  rw [atPoint,unitPart,sub_mul,one_mul,mul_assoc,entry_sub,entry_scale,
    ← coeffX_coeff,coeffX_center,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
  rw [← coeffX_coeff,← vertical_X,coeffX_vertical_mul]
  simp

theorem equal_eighth (hu : u ≠ 0) (hf : span K ∣ b)
    (hd : (C u*d-C v*b).natDegree ≤ 0) : d.eval 0 = d.eval 1 := by
  have he : (C u*d-C v*b).eval 0 = (C u*d-C v*b).eval 1 := by
    rw [eq_C_of_natDegree_eq_zero (by omega : (C u*d-C v*b).natDegree = 0)]
    simp
  obtain ⟨g,rfl⟩ := hf
  simp [span,hu] at he
  exact he

theorem at_first_pair (he : coeffX A 4 = span K^3*C u) (e : EndPoint z ε)
    (hb : Bound (inward 2 5) (center z A) (-26)) :
    entry (atPoint z ε A) 4 3 = ε*u ∧
      entry (atPoint z ε A) 4 4 = -3*ε*entry (atPoint z ε A) 4 3 := by
  rw [at_first (k := 26) (j := 2) hb ε (i := 4) (by decide),at_entry 4 3,
    e.next he,e.value he]
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num <;> ring

variable [CharZero K] [IsAlgClosed K]

theorem Regular.entries (h : Regular P Q f J) (s : Clearance 18 P Q A B)
    (hn : entry (atPoint 0 (-1) A) 4 3 ≠ 0) :
    entry (atPoint 0 (-1) A) 4 3 = -entry (atPoint 1 1 A) 4 3 ∧
    entry (atPoint 0 (-1) A) 4 4 = 3*entry (atPoint 0 (-1) A) 4 3 ∧
    entry (atPoint 1 1 A) 4 4 = -3*entry (atPoint 1 1 A) 4 3 ∧
    entry (atPoint 0 (-1) B) 8 0 = entry (atPoint 1 1 B) 8 0 := by
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have ha (z ε : K) (e : EndPoint z ε) := (s.local_bounds h.toTwoEnds e).1
  have hb (z ε : K) (e : EndPoint z ε) := (s.local_bounds h.toTwoEnds e).2
  obtain ⟨hp,hw⟩ := h.reflected s
  have h₁ : (coeffX A 4).natDegree ≤ 6 :=
    s.boxA.degree (i := 4) (by decide) (d := 24) hp
  obtain ⟨u,hu⟩ := constant_factor (both_dvd (k := 26) ha (by decide)) h₁
  obtain ⟨hl,hm⟩ := at_first_pair hu e₀ (ha _ _ e₀)
  obtain ⟨hr,ht⟩ := at_first_pair hu e₁ (ha _ _ e₁)
  simp only [neg_mul,one_mul,mul_neg,neg_neg,mul_one] at hl hr hm ht
  have hn' : u ≠ 0 := by simpa [hl] using hn
  refine ⟨by rw [hl,hr],hm,by rw [neg_mul]; exact ht,?_⟩
  have hl' : (rowA A 1).coeff 24 ≠ 0 := by
    rw [rowA,slice_coeff,s.boxA.read (i := 4) (j := 6) rfl rfl,
      ← coeffX_coeff,hu,coeff_mul_C,← show (span K^3).natDegree = 6 by
        rw [natDegree_pow,span_degree],coeff_natDegree,(span_monic.pow 3).leadingCoeff,one_mul]
    exact hn'
  obtain ⟨hq,G,hs,hs'⟩ := hw hl'
  have h₂ : (coeffX B 7).natDegree ≤ 6 :=
    s.boxB.degree (i := 7) (by decide) (d := 42) hq
  obtain ⟨v,hv⟩ := constant_factor (both_dvd (k := 40) hb (by decide)) h₂
  rw [value_zero,value_zero]
  refine equal_eighth (v := v) hn' (by
    simpa using both_dvd (k := 26) ha (i := 5) (l := 1) (by decide)) ?_
  apply next_row (a := coeffX A 4) (c := coeffX B 7) (G := G) (by omega)
    (s.boxA.right.horizontal_degree _) (s.boxB.right.horizontal_degree _) (by rw [hu,hv]; ring)
  · rw [← s.boxA.reflection (i := 5) (by decide),← s.boxA.reflection (i := 4) (by decide)]
    exact hs
  rw [← s.boxB.reflection (i := 8) (by decide),← s.boxB.reflection (i := 7) (by decide)]
  exact hs'

end J2.Seven345
