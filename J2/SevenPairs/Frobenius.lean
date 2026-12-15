module

public import J2.SevenPairs.Near

/-! # Cubic phases at the two kinds of nonzero roots in characteristic seventeen -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

variable [CharP K 17]
local notation "φ" => frobenius K 17

theorem fixed_cube (h : φ (a^3) = a^3) : φ (φ a) = a := by
  by_cases hn : a = 0
  · simp [hn]
  have hx : a^48 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    rw [mul_one,← pow_add]
    rw [frobenius_def,← pow_mul] at h
    exact h
  rw [frobenius_def,frobenius_def,← pow_mul,show 17*17 = 48*6+1 by decide,
    pow_succ,pow_mul,hx,one_pow,one_mul]

theorem fixed_six (h : φ (φ a) = a) : φ (a^3)^6 = (a^3)^6 := by
  rw [frobenius_def,frobenius_def,← pow_mul] at h
  rw [frobenius_def,← pow_mul,← pow_mul,← pow_mul,
    show 3*17*6 = 17*17+17 by decide,pow_add,h,← pow_succ']

def Phase (z x : K) := x^3 = 8*(1+z) ∨ x^3 = -(1+z)

theorem phase_fixed (h : Phase z a) (ha : φ (φ a) = a) :
    (1+φ z)^6 = (1+z)^6 := by
  have h' := fixed_six ha
  rcases h with he|he
  · have hn : (8:K) ≠ 0 := by
      exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 8) (by decide)
    rw [he,map_mul,map_ofNat,map_add,map_one,mul_pow,mul_pow] at h'
    exact mul_left_cancel₀ (pow_ne_zero _ hn) h'
  rw [he,map_neg,map_add,map_one,(show Even 6 from ⟨3,rfl⟩).neg_pow,
    (show Even 6 from ⟨3,rfl⟩).neg_pow] at h'
  exact h'

theorem incompatible (hz : z^2-3*z+9 = 0) (h : Phase 2 (2+b*2))
    (ht : Phase z (2+b*z)) : False := by
  have hp : (17:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 17
  have h₂ : (2:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 2) (by decide)
  have h₃ : z^3 = -27 := by linear_combination (z+3)*hz
  have hf : φ z = 3-z := by
    rw [frobenius_def,show 17 = 3*5+2 by decide,pow_add,pow_mul,h₃]
    linear_combination (-27)^5*hz-2532160*(z-3)*hp
  have hb : φ (φ b) = b := by
    have hx : φ (φ (2+b*2)) = 2+b*2 := by
      apply fixed_cube
      rcases h with hu|hu <;> simp only [hu,map_neg,map_add,map_mul,map_one,map_ofNat]
    simp only [map_add,map_mul,map_ofNat] at hx
    exact mul_right_cancel₀ h₂ (add_left_cancel hx)
  have hw := phase_fixed ht (by simp only [map_add,map_ofNat,map_mul,hb,hf,map_sub]; ring)
  rw [hf] at hw
  have he : (7:K)*(2*z-3) = 0 := by
    linear_combination hw-(-30*z^3+135*z^2-625*z+735)*hz-49*(2*z-3)*hp
  have h₇ : (7:K) ≠ 0 := by
    exact_mod_cast natCast_nonzero (K := K) (p := 17) (by decide : 0 < 7) (by decide)
  have h₀ := (mul_eq_zero.mp he).resolve_left h₇
  exact h₇ (by linear_combination (2*z-3)*h₀-4*hz+2*hp)

end J2.SevenPairs
