module

public import J2.RatioMoment.Direction
public import J2.Residue.SingleSeries
public import J2.Transfer.Infinity

/-! # The reverse residue on the horizontal row of size 96 -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem second_orders (h : Horizontal P Q T 2 3 96 24) :
    slice Q (3*24) ≠ 0 ∧ (slice Q (3*24)).natDegree = 3*96 ∧
    ∀ z : K, (slice Q (3*24)).rootMultiplicity z = 3*(row T).rootMultiplicity z := by
  obtain ⟨_,α,_,ha,_,he⟩ := h.powers
  have hs : slice Q (3*24) = C α*(row T)^3 := by
    change row (stripe Q (3*24)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 3 h.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr ha) (pow_ne_zero 3 h.ne),natDegree_C,
    natDegree_pow,h.degree,zero_add],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.ne,zero_add]⟩

theorem reverse_bounds (h : Horizontal P Q T 2 3 96 24)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 24)
    (hr : Fraction Q (P^3) 72 f R) (ha : f ≠ 0) :
    (∃ k : ℕ, f*slice Q 72 ∣ slice R 71*X^k) ∧
    (slice R 71 ≠ 0 → (slice R 71).natDegree + 4 ≤ (f*slice Q 72).natDegree) := by
  obtain ⟨hp,hd,ho⟩ := second_orders h
  have hD := mul_ne_zero ha hp
  have h' : Fraction (Q^1) (y K^0*P^3) 72 f R := by simpa using hr
  have hq : Bound (axis 1) (Q^1) (↑(72:ℕ)) := by
    rw [pow_one]; exact (h.minimal.horizontal_right h.right).bound
  have hj := h.minimal.keller.swap
  constructor
  · let k := (f*slice Q 72).rootMultiplicity 0
    refine ⟨k,?_⟩
    by_cases hn : slice R 71 = 0
    · rw [hn,zero_mul]; exact dvd_zero _
    apply GD.dvd_of_orders hD
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero))]
    by_cases he : t = 0
    · rw [he,order_pow X_ne_zero,simple_order (f := (X:K[X])) (by simp) (by simp),mul_one]
      exact Nat.le_add_left _ _
    obtain ⟨_,hc⟩ := h.clock
    have hh := hc.no_resonance t
    rw [one_mul] at hh
    have hb := hs t he
    have ht := RatioMoment.finite h' (by decide) (by decide) Below.start hq hj
      (by rw [pow_one]; exact hD) hn (z := t) (by
        rw [pow_one]
        change (slice Q (3*24)).rootMultiplicity t < 72
        rw [ho]; omega)
    norm_num at ho ht ⊢
    rw [ho] at ht
    omega
  intro hn
  have ht := RatioMoment.infinity h' (by decide) (by decide) Below.start hq (by decide)
    ha (by rw [pow_one]; exact hp) hn hj (by
      rw [pow_one]; change Bound (dir 1 1) Q ((slice Q (3*24)).natDegree+ (72:ℤ))
      rw [hd]; exact total_bound h.data.right)
    (by rw [pow_one]; change 72 ≤ (slice Q (3*24)).natDegree; rw [hd]; decide)
  rw [pow_one] at ht
  change (slice R 71).natDegree*72+1*(slice Q (3*24)).natDegree ≤ _ at ht
  rw [hd] at ht
  omega

end J2.High360
