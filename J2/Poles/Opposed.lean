module

public import J2.Poles.TwoContributors

/-! # Opposite values for two possibly unequal heavy orders -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {f : K[X]} {a b J : K} {r s D c m N i k l p : ℕ}

/-- Two distinguished roots may have different orders. If all remaining
roots are light at the given index, the same residue gives opposite values. -/
theorem Face.opposed (h : Face r s D c m P Q f J) (hv : AtIndex P Q (r*m) N i 0)
    (ha : f.rootMultiplicity a = k) (hb : f.rootMultiplicity b = l)
    (hk : 0 < k) (hl : 0 < l) (hn : a ≠ b)
    (ho : ∀ x : K, x ≠ a → x ≠ b → f.rootMultiplicity x ≤ p)
    (hc : c*p ≤ D) (hd : (↑(r*D:ℕ)+i-↑(s*D:ℕ):ℤ)*↑(r*p:ℕ) < ↑(r*D:ℕ))
    (hN : i+2*(r*D) < N) :
    ∃ v : K, Value (center a P) (center a Q) (r*k) N i v ∧
      Value (center b P) (center b Q) (r*l) N i (-v) := by
  classical
  have hm : 0 < m := by have := order_le_degree f a; rw [h.degree] at this; omega
  obtain ⟨w,hs,hw⟩ := hv.root_sum (c := 1) (by rw [map_one,one_mul,h.first]) one_ne_zero
    h.monic h.degree (Nat.zero_lt_of_lt h.left) hm (by omega)
  have hf := h.monic.ne_zero
  have ht : ∑ t ∈ ({b,a} : Finset K), w t = 0 := by
    refine Eq.trans (Finset.sum_subset ?_ ?_) hs
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      apply (GD.root_mem hf).mpr
      rcases ht with rfl|rfl <;> omega
    intro t ht he
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    have hh := (GD.root_mem hf).mp ht
    exact h.light_through hh (ho _ he.2 he.1) hc hd hN le_rfl
      (hw t ((rootMultiplicity_pos hf).mp hh))
  rw [Finset.sum_pair hn.symm] at ht
  refine ⟨w a,?_,?_⟩
  · rw [← ha]
    exact hw _ ((rootMultiplicity_pos hf).mp (by omega))
  rw [← hb,← eq_neg_of_add_eq_zero_left ht]
  exact hw _ ((rootMultiplicity_pos hf).mp (by omega))

end J2.Poles
