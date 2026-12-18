module

public import J2.TwoFiftyFive.Triple.Powers
public import J2.ClockReduction.Positive

/-! # Signed weights and fibre counts for the thirty degree clock -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}

def sign (m : ι → ℕ) (i : ι) : ℤ := 2*(m i:ℤ)-3
def exponent (k : ℕ) := if k = 8 then 3 else 2*k

def Each (s : Finset ι) (m : ι → ℕ) :=
  ∀ i ∈ s, m i = 0 ∨ m i = 1 ∨ m i = 8

structure Rows (s : Finset ι) (m : ι → ℕ) : Prop where
  each : Each s m
  heavy : num s m 8 = 3
  light : num s m 1 = 6
  extra : num s m 0 = 11

theorem Each.sum {M : Type*} [AddCommMonoid M] (h : Each s m) (f : ℕ → M) :
    ∑ i ∈ s, f (m i) = num s m 0 • f 0 + num s m 1 • f 1 + num s m 8 • f 8 := by
  have hh (k : ℕ) : ∑ i ∈ fibre s m k, f (m i) = num s m k • f k := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl (fun i hi => by rw [(mem_fibre.mp hi).2])
  have ht := Finset.sum_fiberwise_of_maps_to (s := s) (t := {0,1,8})
    (g := m) (fun i hi => by simpa using h i hi) (fun i => f (m i))
  rw [← ht]
  have he (k : ℕ) : (s.filter (fun i => m i = k)) = fibre s m k := by
    ext i
    rw [Finset.mem_filter,mem_fibre]
  simp [he,hh,add_assoc]

theorem Each.count (h : Each s m) : s.card = num s m 0 + num s m 1 + num s m 8 := by
  simpa using h.sum (fun _ => (1:ℕ))

theorem Each.total (h : Each s m) : ∑ i ∈ s, m i = num s m 1 + 8*num s m 8 := by
  simpa [mul_comm] using h.sum id

theorem Each.weight (h : Each s m) :
    ∑ i ∈ s, sign m i = 13*(num s m 8:ℤ)-num s m 1-3*num s m 0 := by
  have he := h.sum (fun n => 2*(n:ℤ)-3)
  unfold sign
  rw [he]
  simp only [nsmul_eq_mul]
  push_cast
  ring

def size (s : Finset ι) (m : ι → ℕ) := (∑ i ∈ s, exponent (m i))-3

theorem Each.size (h : Each s m) :
    size s m = 2*num s m 1 + 3*num s m 8 - 3 := by
  unfold Reduction.size
  rw [h.sum exponent]
  simp [exponent,mul_comm]

theorem Each.mono (h : Each s m) (ht : t ⊆ s) : Each t m := fun i hi => h i (ht hi)

theorem Rows.sum (h : Rows s m) : ∑ i ∈ s, sign m i = 0 := by
  rw [h.each.weight,h.heavy,h.light,h.extra]; norm_num

theorem Each.ne (h : Each s m) : ∀ i ∈ s, sign m i ≠ 0 := by
  intro i hi
  rcases h i hi with h|h|h <;> norm_num [sign,h]

theorem Each.bound (h : Each s m) : ∀ i ∈ s, (sign m i).natAbs < 19 := by
  intro i hi
  rcases h i hi with h|h|h <;> rw [sign,h] <;> decide

end Reduction

end J2.Eight351
