module

public import J2.Residue.Exact
public import J2.Residue.Finite
public import J2.Path.Horizontal

/-! # Combining the finite poles and the decay at infinity of a horizontal residue -/

@[expose] public section
noncomputable section
namespace J2.Horizontal
open Polynomial Residue

variable {K : Type*} [Field K] {P Q T R : Plane K} {r s A b k n : ℕ} {B : Polynomial K}

theorem top_orders (h : Horizontal P Q T r s A b) :
    slice P (r*b) ≠ 0 ∧ (slice P (r*b)).natDegree = r*A ∧
    ∀ z : K, (slice P (r*b)).rootMultiplicity z = r*(row T).rootMultiplicity z := by
  obtain ⟨α,_,ha,_,he,_⟩ := h.powers
  have hs : slice P (r*b) = C α*(row T)^r := by
    change row (stripe P (r*b)) = _
    rw [he,map_mul,row_C,map_pow]
  have hn := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero r h.ne)
  rw [hs]
  exact ⟨hn,by rw [natDegree_mul (C_ne_zero.mpr ha) (pow_ne_zero r h.ne),natDegree_C,
    natDegree_pow,h.degree,zero_add],fun z => by rw [rootMultiplicity_mul hn,
      rootMultiplicity_C,order_pow h.ne,zero_add]⟩

variable [CharZero K] [IsAlgClosed K]

theorem infinity (h : Horizontal P Q T r s A b) (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0)
    (hn : slice R (r*b-1) ≠ 0) (hk : 0 < k) (hb : k*b ≤ A) :
    (slice R (r*b-1)).natDegree + k ≤ (B*slice P (r*b)).natDegree := by
  obtain ⟨hp,hd,_⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  apply hr.infinity (h.minimal.horizontal h.left).bound hm ha hp hn h.minimal.keller (b := 1)
    _ hk
  · rw [hd,mul_left_comm]
    exact Nat.mul_le_mul_left _ hb
  intro i hi
  have hh := degree_mem hi
  rw [degree_pair,h.data.left,mul_add] at hh
  rw [hd,wt_dir,Nat.cast_one,mul_one,mul_one,mul_one]
  omega

/-- The decay at infinity forces a heavy centre whose pole, after integration,
exceeds its share of the degree of the horizontal polynomial. -/
theorem large_pole_of_decay (h : Horizontal P Q T r s A b) (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0)
    (hn : slice R (r*b-1) ≠ 0)
    (hl : (slice R (r*b-1)).natDegree + k ≤ (B*slice P (r*b)).natDegree) (hk : n+A < n*k) :
    ∃ t : K, b < (row T).rootMultiplicity t ∧
      n*((slice R (r*b-1)).rootMultiplicity t + 1) + (row T).rootMultiplicity t <
        n*(B*slice P (r*b)).rootMultiplicity t := by
  obtain ⟨hp,hd,ho⟩ := h.top_orders
  have hm := Nat.mul_pos h.data.left_pos h.pos
  have he := hr.exact_of_keller (h.minimal.horizontal h.left) hm hp h.minimal.keller
  by_contra! hx
  have hv := he.weighted_degree hn h.ne n (by
    intro t
    rcases lt_or_ge b ((row T).rootMultiplicity t) with ht|ht
    · exact hx t ht
    obtain ⟨_,_,hj⟩ := h.minimal.keller
    obtain ⟨_,hc⟩ := h.clock
    have hs := hc.no_resonance t
    rw [one_mul] at hs
    have hi := hr.finite (h.minimal.horizontal h.left).bound hj hp hn (z := t)
      (by rw [ho]; exact Nat.mul_lt_mul_of_pos_left (by omega) h.data.left_pos)
    rw [rootMultiplicity_mul (mul_ne_zero ha hp)]
    exact (Nat.mul_le_mul_left _ (hi.trans (Nat.le_succ _))).trans (Nat.le_add_right _ _))
  have hu := Nat.mul_le_mul_left n hl
  rw [mul_add] at hu
  rw [mul_add,mul_one,h.degree] at hv
  omega

theorem large_pole (h : Horizontal P Q T r s A b) (hr : Fraction P Q (r*b) B R) (ha : B ≠ 0)
    (hn : slice R (r*b-1) ≠ 0) (hb : k*b ≤ A) (hk : n+A < n*k) :
    ∃ t : K, b < (row T).rootMultiplicity t ∧
      n*((slice R (r*b-1)).rootMultiplicity t + 1) + (row T).rootMultiplicity t <
        n*(B*slice P (r*b)).rootMultiplicity t := by
  exact h.large_pole_of_decay hr ha hn
    (h.infinity hr ha hn (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hk)) hb) hk

end J2.Horizontal
