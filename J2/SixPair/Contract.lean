module

public import J2.SixPair.Shapes
public import J2.ElevenFive.Constant

/-! # Contraction excludes the square and cube with multiplicities five and one -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {a b : K} {i j k m n p : ℕ}
local notation "L" => Good.linear
local notation "Φ" => frobenius K 29

theorem small (a b : K) : contract 29 (L a^4*L b^24) = 1 := by
  ext i
  rw [coeff_contract (by decide),coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n => (L a^4).coeff m*(L b^24).coeff n)]
  by_cases hi : i = 0
  · simp [hi,ElevenFive.coeff_linear]
  rw [coeff_one,ite_eq_right hi]
  apply Finset.sum_eq_zero
  intro j _
  rw [ElevenFive.coeff_linear,ElevenFive.coeff_linear]
  by_cases hj : 4 < j
  · rw [Nat.choose_eq_zero_of_lt hj,Nat.cast_zero,zero_mul,zero_mul]
  rw [Nat.choose_eq_zero_of_lt (show 24 < i*29-j by omega),Nat.cast_zero,zero_mul,mul_zero]

variable [CharP K 29]

theorem Special.distinct (h : Special (L a^10*L b^2) (L a^15*L b^3) (L a*L b^6))
    (hn : a ≠ b) : False := by
  have hh := h.test a (by ring)
  rw [show (L a^10*L b^2)^2*(L a^15*L b^3)^26 =
    L a^4*L b^24*(L a^14*L b^2)^29 by ring,Good.contract_mul_power (by decide),small] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  have ha : (L a).map Φ ≠ 0 := (Polynomial.map_ne_zero_iff (frobenius K 29).injective).mpr (linear_ne a)
  have hb : (L b).map Φ ≠ 0 := (Polynomial.map_ne_zero_iff (frobenius K 29).injective).mpr (linear_ne b)
  have he : (L a).map Φ = (L b).map Φ := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 15 ha) (pow_ne_zero 2 hb))
    linear_combination hh
  have ht := congrArg (fun f : K[X] => f.coeff 1) (Polynomial.map_injective Φ (frobenius K 29).injective he)
  exact hn (by simpa [Good.linear] using ht)

theorem Special.split [IsAlgClosed K] (h : Special f g l) (hz : f.coeff 1 = 0) :
    ∃ a b : K, a ≠ b ∧ f = L a^11*L b ∧ g = L a^2*L b^16 := by
  cases h.shape hz with
  | equal a b _ _ hab => exact (h.distinct hab).elim
  | split a b _ _ hab => exact ⟨a,b,hab,rfl,rfl⟩

end J2.SixPair
