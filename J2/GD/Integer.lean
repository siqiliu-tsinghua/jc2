module

public import J2.GD.Polynomial

/-! # The integer obstruction (246) for one or several orbits -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {f N D : Polynomial K}
  {m n p k : ℕ} {c : K}

theorem at_zero (hc : Nat.Coprime p k) (h : Character p k N D) (hn : N.eval 0 ≠ 0) :
    p ∣ D.rootMultiplicity 0 + 1 := by
  apply hc.dvd_of_dvd_mul_left
  unfold Character at h
  rw [rootMultiplicity_eq_zero hn,Nat.cast_zero,zero_sub,← neg_add',mul_neg,Int.dvd_neg] at h
  exact_mod_cast h

variable [CharZero K] [IsAlgClosed K]
namespace Negative

theorem degree (h : Negative m n f N D c) (hr : IsRelPrime N D) :
    N.natDegree = D.natDegree+1 := by
  obtain ⟨B,hb⟩ := h.divides hr
  have hn : B ≠ 0 := right_ne_zero_of_mul (ne_of_eq_of_ne hb.symm (pow_ne_zero _ h.nz))
  exact op_degree h.source hn h.denom
    ((clock_iff h.pos h.den h.nz h.denom hn h.source hb).mp h)

theorem linear (h : Negative m n f N D c) (hr : IsRelPrime N D)
    (hd : D.natDegree = 0) : ∃ z : K, f.rootMultiplicity z = f.natDegree := by
  classical
  have he := h.degree hr
  have h₁ := (IsAlgClosed.splits N).natDegree_eq_card_roots
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp (show N.roots.card = 1 by omega)
  have ha : f.roots = Multiset.replicate f.natDegree z := by
    apply Multiset.eq_replicate.mpr
    refine ⟨(IsAlgClosed.splits f).natDegree_eq_card_roots.symm,fun y hy => ?_⟩
    have hn : N.IsRoot y := by
      by_contra hn
      have ht := h.at_order (z := y) hn
      rw [show D.rootMultiplicity y = 0 by have := order_le_degree D y; omega,mul_zero] at ht
      have hh := (rootMultiplicity_pos h.nz).mpr ((mem_roots h.nz).mp hy)
      exact (Nat.mul_pos h.pos hh).ne' ht
    simpa [hz] using (mem_roots h.nonzero).mpr hn
  exact ⟨z,by rw [← count_roots,ha,Multiset.count_replicate_self]⟩

theorem some_pole (h : Negative m n f N D c) (hr : IsRelPrime N D)
    (hf : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree) :
    ∃ z : K, 0 < D.rootMultiplicity z := by
  have hd : D.natDegree ≠ 0 := fun hz => by
    obtain ⟨z,he⟩ := h.linear hr hz
    exact hf z he
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root D
    (by simp [degree_eq_natDegree h.denom,hd])
  exact ⟨z,(rootMultiplicity_pos h.denom).mpr hz⟩

theorem integral (h : Negative m n f N D c)
    (hf : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree) :
    ∃ z : K, 0 < f.rootMultiplicity z ∧ n ∣ m*f.rootMultiplicity z := by
  obtain ⟨U,V,g,_,_,hr,hu⟩ := h.reduce
  obtain ⟨z,hz⟩ := hu.some_pole hr hf
  obtain ⟨hp,he⟩ := hu.pole hr hz
  exact ⟨z,hp,V.rootMultiplicity z,he⟩

theorem orbit (h : Negative m n f N D c) (hc : Nat.Coprime p k)
    (χ : Character p k N D) (hf : ∀ z : K, f.rootMultiplicity z ≠ f.natDegree) :
    (∃ z : K, z ≠ 0 ∧ 0 < f.rootMultiplicity z ∧ n ∣ m*f.rootMultiplicity z) ∨
    (∃ d : ℕ, 0 < d ∧ m*f.rootMultiplicity 0 = n*d ∧ p ∣ d+1) := by
  obtain ⟨U,V,g,rfl,rfl,hr,hu⟩ := h.reduce
  obtain ⟨z,hz⟩ := hu.some_pole hr hf
  obtain ⟨hp,he⟩ := hu.pole hr hz
  by_cases h₀ : z = 0
  · subst z
    exact .inr ⟨V.rootMultiplicity 0,hz,he,at_zero hc (χ.mul h.nonzero h.denom)
      (prime_eval hr ((rootMultiplicity_pos hu.denom).mp hz))⟩
  · exact .inl ⟨z,h₀,hp,V.rootMultiplicity z,he⟩

end Negative
end J2.GD
