module

public import J2.Opposite.Edge
public import J2.Crossing.Direct

/-! # Integer obstruction and the strict upper bound in (254) -/

@[expose] public section
noncomputable section
namespace J2.Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {r s A B p k w : ℕ} {c : K}

/-- This disjunction is necessary even for many nonzero orbits. With
just one orbit its order is determined by the remaining mass. -/
theorem Edge.alternatives (h : Edge P Q H r s A B p k w c)
    (hk : Keller P Q) (hr : 0 < r) :
    (∃ z : K, z ≠ 0 ∧ 0 < (row H).rootMultiplicity z ∧
      w ∣ (k-p)*(row H).rootMultiplicity z) ∨
    (∃ d : ℕ, (k-p)*(row H).rootMultiplicity 0 = w*d ∧ p ∣ d+1) := by
  by_cases ht : p = 1 ∧ (row H).rootMultiplicity 0 = 0
  · exact .inr ⟨0,by rw [ht.2,mul_zero,mul_zero],by rw [ht.1]⟩
  have hf : ∀ z : K, (row H).rootMultiplicity z ≠ (row H).natDegree := by
    have hl := h.gap.trans_eq h.degree.symm
    by_cases he : 0 < (row H).rootMultiplicity 0
    · exact not_full_of_order h.ne he hl
    intro z hz
    have hn : z ≠ 0 := by intro h₀; rw [h₀] at hz; exact hl.ne hz
    have hp : 1 < p := by have := h.pp; omega
    have hd := h.gaps.order_bound hn
    rw [hz] at hd
    exact (Nat.mul_lt_mul_of_pos_right hp (show 0 < (row H).natDegree by omega)).not_ge
      (by rwa [one_mul])
  obtain ⟨_,_,he,hχ⟩ := h.clock hk hr
  rcases he.orbit h.primitive hχ hf with h₁|⟨d,_,hd,hp⟩
  · exact .inl h₁
  · exact .inr ⟨d,hd,hp⟩

theorem Edge.mass_lt (h : Edge P Q H r s A B p k w c)
    (hk : Keller P Q) (hr : 0 < r) : (p-1)*w < (k-p)*B := by
  have hp := h.pp
  have hw := h.wp
  have hm := Nat.sub_pos_of_lt h.slope
  rcases h.alternatives hk hr with ⟨z,hz,ho,hd⟩|⟨d,hd,hq⟩
  · have h₁ := (h.gaps.order_bound hz).trans_eq h.degree
    have h₂ := Nat.le_of_dvd (Nat.mul_pos hm ho) hd
    calc
      _ < p*w := Nat.mul_lt_mul_of_pos_right (by omega) hw
      _ ≤ p*((k-p)*(row H).rootMultiplicity z) := Nat.mul_le_mul_left p h₂
      _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h₁
  · have h₁ := Nat.le_of_dvd (Nat.succ_pos d) hq
    calc
      _ ≤ d*w := Nat.mul_le_mul_right _ (by omega)
      _ = (k-p)*(row H).rootMultiplicity 0 := by rw [hd,mul_comm]
      _ < _ := Nat.mul_lt_mul_of_pos_left h.gap hm

theorem Edge.upper (h : Edge P Q H r s A B p k w c)
    (hk : Keller P Q) (hr : 0 < r) : w+B < A := by
  have he := h.weight
  have hp := h.pp
  have hs := h.slope
  have ht := Nat.cast_lt (α := ℤ) |>.mpr (h.mass_lt hk hr)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hs.le,Nat.cast_sub hp,Nat.cast_one] at ht
  apply Nat.cast_lt (α := ℤ) |>.mp
  rw [Nat.cast_add]
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg p)
  linear_combination ht + he

theorem separated (h : Normal P Q r s A B) : B+2 ≤ A := by
  obtain ⟨c,H,p,k,w,e⟩ := exists_edge h
  have := e.upper h.minimal.keller h.data.left_pos
  have := e.wp
  omega

end J2.Opposite
