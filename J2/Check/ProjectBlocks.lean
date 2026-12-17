module

public import J2.Check.ProjectRows

/-! # Checking the weights of a block of unmodified equations -/

@[expose] public section
namespace J2.Check

/-- Check only the possible divisors up to a shared bound on the square roots.
The bound itself is checked for every prime label. -/
theorem primes_of_trial_division {xs : List ℕ} (k : ℕ)
    (h : ∀ p ∈ xs, 2 ≤ p ∧ p < k*k ∧ ∀ d ∈ List.range k, 2 ≤ d → ¬d ∣ p) :
    ∀ p ∈ xs, Nat.Prime p := by
  intro p hp
  obtain ⟨h₂,hk,hd⟩ := h p hp
  exact Nat.prime_def_le_sqrt.mpr ⟨h₂,fun d h₂d hdp =>
    hd d (List.mem_range.mpr (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hk))) h₂d⟩

theorem plain_all_split {S : System} {rs : List (ℕ × ℕ)} {f : Sum → Bool} (n : ℕ)
    (a : (plain S (rs.take n)).all f = true)
    (b : (plain S (rs.drop n)).all f = true) : (plain S rs).all f = true := by
  unfold plain at *
  conv_lhs => rw [← List.take_append_drop n rs,List.map_append,List.all_append,a,b]
  rfl

end J2.Check
