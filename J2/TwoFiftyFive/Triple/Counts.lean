module

public import J2.ClockReduction.Input

/-! # Multiplicity counts and signed weights at the twelve clock nodes -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {ι : Type*} {s t : Finset ι} {m : ι → ℕ}

def sign (m : ι → ℕ) (i : ι) : ℤ := 4*(m i:ℤ)-5

def exponent (k : ℕ) := if k = 3 then 2 else 3*k

abbrev num (s : Finset ι) (m : ι → ℕ) (k : ℕ) := (fibre s m k).card

structure Distribution (s : Finset ι) (m : ι → ℕ) : Prop where
  count : s.card = 12
  total : (∑ i ∈ s, m i) = 15
  upper : ∀ i ∈ s, m i ≤ 3
  simple : 0 < num s m 1
  triple : 3 ≤ num s m 3

theorem count_sum {M : Type*} [AddCommMonoid M] (h : ∀ i ∈ s, m i ≤ 3) (f : ℕ → M) :
    ∑ i ∈ s, f (m i) = num s m 0 • f 0 + num s m 1 • f 1 +
      num s m 2 • f 2 + num s m 3 • f 3 := by
  have hh (k : ℕ) : ∑ i ∈ fibre s m k, f (m i) = num s m k • f k := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl (fun i hi => by rw [(mem_fibre.mp hi).2])
  have ht := Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.range 4)
    (g := m) (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (h _ hi))) (fun i => f (m i))
  rw [← ht]
  have he (k : ℕ) : (s.filter (fun i => m i = k)) = fibre s m k := by
    ext i
    rw [Finset.mem_filter,mem_fibre]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,he,hh,zero_add]

theorem counts (h : ∀ i ∈ s, m i ≤ 3) :
    s.card = num s m 0 + num s m 1 + num s m 2 + num s m 3 ∧
    (∑ i ∈ s, m i) = num s m 1 + 2*num s m 2 + 3*num s m 3 := by
  constructor
  · simpa using count_sum h (fun _ => (1:ℕ))
  simpa [mul_comm] using count_sum h id

theorem sum_exponent (h : ∀ i ∈ s, m i ≤ 3) :
    (∑ i ∈ s, exponent (m i)) + 7*num s m 3 = 3*(∑ i ∈ s, m i) := by
  have he := count_sum h exponent
  rw [show exponent 0 = 0 by rfl,show exponent 1 = 3 by rfl,
    show exponent 2 = 6 by rfl,show exponent 3 = 2 by rfl] at he
  simp only [smul_eq_mul] at he
  have := (counts h).2
  omega

theorem sum_signed (s : Finset ι) (m : ι → ℕ) :
    ∑ i ∈ s, sign m i = 4*((∑ i ∈ s, m i : ℕ):ℤ)-5*s.card := by
  simp only [sign,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
    Nat.cast_sum,mul_comm (s.card:ℤ)]

theorem num_sub (m : ι → ℕ) (ht : t ⊆ s) (k : ℕ) : num t m k ≤ num s m k :=
  Finset.card_le_card (fun _ hi => mem_fibre.mpr ⟨ht (mem_fibre.mp hi).1,(mem_fibre.mp hi).2⟩)

theorem num_sdiff (m : ι → ℕ) (ht : t ⊆ s) (k : ℕ) :
    num (s \ t) m k + num t m k = num s m k := by
  have he : fibre (s \ t) m k = fibre s m k \ fibre t m k := by
    ext i
    simp only [mem_fibre,Finset.mem_sdiff]
    tauto
  unfold num
  rw [he,Finset.card_sdiff_of_subset (by
    intro i hi
    exact mem_fibre.mpr ⟨ht (mem_fibre.mp hi).1,(mem_fibre.mp hi).2⟩),
    Nat.sub_add_cancel (num_sub m ht k)]

theorem Distribution.bounds (h : Distribution s m) :
    num s m 3 ≤ 4 ∧ num s m 2 ≤ 2 ∧ 2*num s m 2 + 3*num s m 3 ≤ 14 := by
  have := (counts h.upper).2
  have := h.total
  have := h.triple
  have := h.simple
  omega

theorem Distribution.weight (h : Distribution s m) : ∀ i ∈ s, (sign m i).natAbs < 11 := by
  intro i hi
  have := h.upper i hi
  unfold sign
  omega

theorem Distribution.positive_size (h : Distribution s m)
    (ht : t ⊆ s) (hl : t.card < 12)
    (hp : 0 < ∑ i ∈ t, sign m i) (hd : (11:ℤ) ∣ ∑ i ∈ t, sign m i) :
    (t.card = 5 ∧ ∑ i ∈ t, m i = 9) ∨
    (t.card = 6 ∧ ∑ i ∈ t, m i = 13) ∨
    (t.card = 9 ∧ ∑ i ∈ t, m i = 14) := by
  have hu := (Finset.sum_le_sum_of_subset ht (f := m)).trans h.total.le
  have hv := Finset.sum_le_card_nsmul t m 3 (fun i hi => h.upper i (ht hi))
  rw [smul_eq_mul] at hv
  rw [sum_signed] at hp hd
  have ha : ∑ i ∈ t, m i ≤ 3*t.card := by rw [Nat.mul_comm]; exact hv
  have hb : ∑ i ∈ t, m i ≤ 15 := hu
  have check : ∀ (n : ℕ), n < 12 → ∀ (b : ℕ), b ≤ 15 → b ≤ 3*n → 0 < 4*(b:ℤ)-5*n → (11:ℤ) ∣ 4*(b:ℤ)-5*n →
      (n = 5 ∧ b = 9) ∨ (n = 6 ∧ b = 13) ∨ (n = 9 ∧ b = 14) := by
    intro n hn b hb hc hd he
    interval_cases n <;> omega
  exact check _ hl _ hb ha hp hd

end J2.TwoFiftyFive.Triple
