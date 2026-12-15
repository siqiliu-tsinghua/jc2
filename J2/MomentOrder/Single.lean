module

public import J2.MomentOrder.Column
public import J2.Residue.RootSum

/-! # Unweighted tests with one heavy root and strictly lighter neighbors -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

open Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q R : Plane K} {f : K[X]} {z J : K}
    {r s B D γ c k l i m n p N E F E' F' : ℕ}

theorem FullClass.others (t : FullClass r s D c B γ k l P Q R f J)
    (hb : B ≤ 2*k) (hk : 0 < k) (hz : z ≠ 0) : f.rootMultiplicity z ≤ l := by
  rcases t.masses z with h|h
  · exact h
  have hc : (group f k).card ≤ 1 :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (t.count.trans_le hb))
  exact (hz (Finset.card_le_one.mp hc z ((mem_group hk).mpr h)
    0 ((mem_group hk).mpr t.root))).elim

variable [CharZero K] [IsAlgClosed K]

/-- At a fixed index the whole residue is contributed by the
origin if each other factor is individually too light. -/
theorem at_heavy {a v : K} (hx : AtIndex P Q (r*m) N i v) (hs : PowerSource P Q E F c)
    (ha : a ≠ 0) (hb : border P = C a*f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m)
    (ho : f.rootMultiplicity 0 = k) (hk : 0 < k) (hl : ∀ z, z ≠ 0 → f.rootMultiplicity z ≤ l)
    (h₁ : c*(r*l) ≤ E) (h₂ : ((E:ℤ)+i-F)*↑(r*l:ℕ) < E) (hN : i+2*E < N) :
    Value P Q (r*k) N i v := by
  obtain ⟨w,hw,ht⟩ := hx.root_sum hb ha hf hd hr hm (by omega)
  have h₀ : 0 ∈ f.roots.toFinset := (GD.root_mem hf.ne_zero).mpr (by omega)
  rw [Finset.sum_eq_single_of_mem 0 h₀] at hw
  · have hv := ht 0 ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
    rw [ho,hw] at hv
    simpa [center] using hv
  intro z hz hn
  have ht' := (GD.root_mem hf.ne_zero).mp hz
  refine light (hs.centered z) hN (l := r*l) (by exact_mod_cast h₁) h₂
    (Nat.mul_pos hr ht') (Nat.mul_le_mul_left r (hl z hn)) (W := 1) ?_
  rw [one_mul]
  exact ht z ((rootMultiplicity_pos hf.ne_zero).mp ht')

/-- When there is a unique heavy root, an unweighted test above
the ceiling is supported at that root alone. -/
theorem single_test (hs : Source P Q E F c) (hc : (c:ℤ) ≤ (E:ℤ)+F)
    (hp : Level (dir 1 γ) P (r*m)) (hq : Level (dir 1 γ) Q n)
    (hb : border P = f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hγ : 0 < γ)
    (he : E+E' = r*m*γ) (he' : F+F' = n*γ) (hc' : ((γ:ℤ)-c)*(r*m:ℕ) ≤ E')
    (ho : f.rootMultiplicity 0 = k) (hk : 0 < k) (hl : ∀ z, z ≠ 0 → f.rootMultiplicity z ≤ l)
    (h₁ : c*(r*l) ≤ E) (h₂ : ((E:ℤ)+i-↑(F*p:ℕ))*↑(r*l:ℕ) < E)
    (h₃ : F*p*(r*m)+E < i*(r*m)+E*(r*m)) (hN : i+2*E < N) :
    Value P (Q^p) (r*k) N i 0 := by
  have hdeg : (border P).natDegree = r*m := by rw [hb,natDegree_pow,hd]
  have hx : AtIndex P (Q^p) (r*m) N i 0 := by
    have hh := power_top (p := p) (N := N) (i := i) hs hc hp hq hdeg (Nat.mul_pos hr hm)
      hγ he he' hc' natDegree_one monic_one (by simpa using h₃) (by intro q hq; omega)
    simpa using hh
  exact at_heavy hx (hs.power p) one_ne_zero (by simpa using hb) hf hd hr hm ho hk hl h₁ h₂ hN

end J2.MomentOrder
