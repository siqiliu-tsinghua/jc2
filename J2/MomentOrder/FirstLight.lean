module

public import J2.MomentOrder.Target

/-! # Contribution of one light pole at its first possible nonzero index -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q : Plane K} {f : K[X]} {z : K}
    {E F k m n d j i N : ℕ} {c : ℤ} {a : ℕ → K → ℕ → K}

open scoped Classical

/-- Only earlier moments at the same root enter this local order estimate.
An unrelated pole can already have a nonzero residue. -/
theorem first_light [CharZero K] [IsAlgClosed K] (hs : Ratio P Q E F c)
    (ha : ∀ l ≤ n, Readings P Q f N l d (a l))
    (hz : z ∈ f.roots.toFinset) (hk : f.rootMultiplicity z = k) (hp : 0 < k)
    (hc : c*k ≤ E) (hN : i+2*E < N) (hi : i ≤ n)
    (ht : ((E:ℤ)+i-F)*k < 2*E) (h₀ : ∀ l < i, a l z 0 = 0)
    (hj : j ≤ d) (hj' : 0 < j) : a i z j = 0 := by
  have hv (l : ℕ) (hl : l ≤ n) (p : ℕ) (hu : p ≤ d) :
      Value (center z P) (y K^p*center z Q) k N l (a l z p) := by
    rw [← hk]
    exact ha l hl z hz p hu
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    obtain ⟨B,R,hr,hb,he⟩ := hv i hi j hj
    rw [← he]
    refine centered hr hb hp (hs.centered z) hc hN ?_ ?_
    · exact ht.trans_le (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _))
    intro p hl
    obtain ⟨D,S,hs',hd,_⟩ := hv i hi p (by omega)
    refine ⟨S,replace_factor hs' hr (hd.trans hb.symm),fun l hl' => ?_⟩
    have he₀ : a l z p = 0 := by
      by_cases he' : p = 0
      · rw [he']; exact h₀ l hl'
      exact ih l hl' (by omega) (by omega)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)) ht)
        (fun u hu => h₀ u (by omega)) (by omega) (by omega)
    exact (Value.unique ⟨_,_,hs',hd,rfl⟩ (hv l (by omega) p (by omega)) (by omega)).trans he₀

/-- At a given index only the origin and z have nonzero readings. If only
the constant term survives at z, its contribution to weight j is z^j. -/
theorem Readings.two [IsAlgClosed K] {b : K → ℕ → K} {v : K}
    (h : Readings P Q f N i d b) (hm : 0 < m) (hi : i < N)
    (hp : Probe P (y K^j*Q) f m N i v) (hj : j ≤ d)
    (h₀ : 0 ∈ f.roots.toFinset) (hz : z ∈ f.roots.toFinset) (hne : z ≠ 0)
    (hl : ∀ p ≤ d, 0 < p → b z p = 0)
    (hr : ∀ t ∈ f.roots.toFinset, t ≠ 0 → t ≠ z → ∀ p ≤ d, b t p = 0) :
    v = b 0 j + z^j*b z 0 := by
  rw [← h.sum hm hi (v := v) (g := X^j) (by simpa using hp) (by simpa using hj)]
  rw [← Finset.add_sum_erase _ _ h₀,Finset.sum_eq_single_of_mem z
    (Finset.mem_erase.mpr ⟨hne,hz⟩)]
  · congr 1
    · simp [coeff_X_pow,ite_mul,Finset.mem_range.mpr (show j < d+1 by omega)]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [coeff_zero_eq_eval_zero]
    intro p hp' hn
    rw [hl _ (by have := Finset.mem_range.mp hp'; omega) (by omega),mul_zero]
  intro t ht ht'
  obtain ⟨ht₀,ht⟩ := Finset.mem_erase.mp ht
  apply Finset.sum_eq_zero
  intro p hp'
  rw [hr t ht ht₀ ht' p (by have := Finset.mem_range.mp hp'; omega),mul_zero]

end J2.MomentOrder
