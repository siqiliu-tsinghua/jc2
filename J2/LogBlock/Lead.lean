module

public import J2.LogBlock.Window

/-! # Leading coefficients read from a truncated valuation ring -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

theorem cut_dvd (hi : i ≤ n) (he : proj a n b = proj a n a^i*proj a n c) :
    a^i ∣ b := by
  rw [← map_pow,← map_mul,same_cut] at he
  exact (dvd_sub_left ((dvd_mul_right (a^i) c))).mp ((pow_dvd_pow a hi).trans he)

theorem cut_cancel (ha : a ≠ 0) (hi : i ≤ n) (he : proj a n a^i*proj a n b = 0) :
    a^(n-i) ∣ b := by
  rw [← map_pow,← map_mul,vanish] at he
  obtain ⟨z,hz⟩ := he
  refine ⟨z,mul_left_cancel₀ (pow_ne_zero i ha) ?_⟩
  rw [hz,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem cut_read (ha : a ≠ 0) (hr : red a = 0) (hi : i < n)
    (he : proj a n a^i*proj a n b = 0) : red b = 0 :=
  cut_unit hr ((dvd_pow_self _ (by omega : n-i ≠ 0)).trans (cut_cancel ha hi.le he))

theorem cut_factor (hr : red a = 0) (hi : i < n)
    (he : proj a n b = proj a n a^i*proj a n c) :
    ∃ z : O, b = a^i*z ∧ red z = red c := by
  rw [← map_pow,← map_mul,same_cut] at he
  obtain ⟨d,hd⟩ := he
  refine ⟨a^(n-i)*d+c,?_,?_⟩
  · rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le hi.le,← hd,sub_add_cancel]
  · rw [map_add,map_mul,map_pow,hr,zero_pow (by omega : n-i ≠ 0),zero_mul,zero_add]

theorem cut_lead (ha : a ≠ 0) (hr : red a = 0) (hi : i < n) (hc : red c ≠ 0)
    (he : proj a n b = proj a n a^i*proj a n c) :
    b ≠ 0 ∧ b ∣ a^i := by
  obtain ⟨z,rfl,hz⟩ := cut_factor hr hi he
  have hu := (residue_ne_zero_iff_isUnit z).mp (hz.trans_ne hc)
  exact ⟨mul_ne_zero (pow_ne_zero _ ha) hu.ne_zero,
    (mul_dvd_mul (dvd_refl _) hu.dvd : a^i*z ∣ a^i*1).trans (by rw [mul_one])⟩

end J2.LogBlock
