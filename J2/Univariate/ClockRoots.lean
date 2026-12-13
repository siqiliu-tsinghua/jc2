module

public import J2.Univariate.Clock

/-! # Root multiplicities and integral ratios in the clock equation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {m n : ℕ} {f h : Polynomial K} {c z : K}

/-- Cancel a scalar multiple of a polynomial with the same degree. -/
theorem lower_natDegree (hf : f ≠ 0) (hh : h ≠ 0) (he : f.natDegree = h.natDegree)
    (hn : 0 < h.natDegree) :
    ∃ b : K, (h - C b * f).natDegree < h.natDegree := by
  let b := h.leadingCoeff / f.leadingCoeff
  have hb : b ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hh) (leadingCoeff_ne_zero.mpr hf)
  have hle := natDegree_sub_le h (C b*f)
  rw [natDegree_C_mul hb,he,max_self] at hle
  refine ⟨b,lt_of_le_of_ne hle ?_⟩
  intro hdeg
  have hz : h-C b*f ≠ 0 := fun heq => by rw [heq,natDegree_zero] at hdeg; omega
  apply leadingCoeff_ne_zero.mpr hz
  rw [← coeff_natDegree,hdeg,coeff_sub,coeff_C_mul,coeff_natDegree,← he,coeff_natDegree]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hf)).symm

theorem Clock.sub_power (e : Clock m n f h c) {j : ℕ} (he : m = n*j) (b : K) :
    Clock m n f (h-C b*f^j) c := by
  refine ⟨e.pos,e.den,e.nz,e.source,?_⟩
  rw [derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
  calc
    _ = ((m:Polynomial K)*h*derivative f - n*f*derivative h) +
        (n:Polynomial K)*C b*(f*derivative (f^j)) -
        (m:Polynomial K)*C b*f^j*derivative f := by ring
    _ = _ := by rw [e.eqn,scaled_derivative_pow,he,Nat.cast_mul]; ring

variable [CharZero K]

theorem Clock.reduce_integer (e : Clock m n f h c) (hf : 0 < f.natDegree)
    (hd : n ∣ m) : ∃ h' : Polynomial K, Clock m n f h' c ∧ h'.natDegree ≤ 1 := by
  by_cases hh : h.natDegree ≤ 1
  · exact ⟨h,e,hh⟩
  obtain ⟨j,hj⟩ := hd
  have hd' := e.degree hf (by omega)
  have he : (f^j).natDegree = h.natDegree := by
    rw [natDegree_pow]
    rw [hj,mul_assoc] at hd'
    exact Nat.mul_left_cancel e.den hd'
  obtain ⟨b,hb⟩ := lower_natDegree (pow_ne_zero _ e.nz) e.nonzero he (by omega)
  have e' := e.sub_power hj b
  refine ⟨_,e',?_⟩
  by_contra! hgt
  exact hb.ne (Nat.mul_left_cancel e.den ((e'.degree hf hgt).symm.trans hd'))

variable [IsAlgClosed K]

theorem Clock.linear_root (e : Clock m n f h c) (hf : 0 < f.natDegree)
    (hh : h.natDegree ≤ 1) : ∃ z : K, f.rootMultiplicity z = f.natDegree := by
  classical
  have hcard := (IsAlgClosed.splits f).natDegree_eq_card_roots
  have hcov (x : K) (hx : x ∈ f.roots) : x ∈ h.roots :=
    (mem_roots e.nonzero).mpr (e.at_root ((mem_roots e.nz).mp hx)).1
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0 < f.roots.card by omega))
  have hs : h.roots.card = 1 := by
    have hle := card_roots' h
    have hpos : 0 < h.roots.card := Multiset.card_pos.mpr fun h₀ => by
      have hx' := hcov x hx
      simp [h₀] at hx'
    omega
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp hs
  have he : f.roots = Multiset.replicate f.natDegree z := by
    apply Multiset.eq_replicate.mpr
    refine ⟨hcard.symm,fun y hy => ?_⟩
    simpa [hz] using hcov y hy
  exact ⟨z,by rw [← count_roots,he,Multiset.count_replicate_self]⟩

theorem Clock.one_root_of_dvd (e : Clock m n f h c) (hf : 0 < f.natDegree) (hd : n ∣ m) :
    ∃ z : K, f.rootMultiplicity z = f.natDegree := by
  obtain ⟨_,e',hle⟩ := e.reduce_integer hf hd
  exact e'.linear_root hf hle

theorem Clock.heavy (e : Clock m n f h c) (hgt : n < m*f.natDegree) :
    ∃ z : K, n < m*f.rootMultiplicity z := by
  classical
  have hf : 0 < f.natDegree := Nat.pos_of_ne_zero fun he => by simp [he] at hgt
  by_cases hh : h.natDegree ≤ 1
  · obtain ⟨z,hz⟩ := e.linear_root hf hh
    exact ⟨z,by rw [hz]; exact hgt⟩
  have hdeg := e.degree hf (by omega)
  by_contra! hn
  have hd : f^m ∣ h^(n-1) := by
    apply (IsAlgClosed.splits (f^m)).dvd_of_roots_le_roots (pow_ne_zero _ e.nz)
    apply Multiset.le_iff_count.mpr
    intro z
    rw [roots_pow,roots_pow,Multiset.count_nsmul,Multiset.count_nsmul,count_roots,count_roots]
    by_cases hr : f.IsRoot z
    · have h₁ := (rootMultiplicity_pos e.nonzero).mpr (e.at_root hr).1
      have h₂ := lt_of_le_of_ne (hn z) (e.no_resonance z)
      exact (show m * f.rootMultiplicity z ≤ n-1 by omega).trans
        (Nat.le_mul_of_pos_right _ h₁)
    · rw [rootMultiplicity_eq_zero hr,mul_zero]; exact Nat.zero_le _
  have hle := natDegree_le_of_dvd hd (pow_ne_zero _ e.nonzero)
  rw [natDegree_pow,natDegree_pow,hdeg] at hle
  have hp := e.den
  exact hle.not_gt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

end J2
