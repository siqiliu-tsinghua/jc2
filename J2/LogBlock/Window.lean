module

public import J2.LogBlock.Divide

/-! # Quotients for keeping one or two digits at a ramified scale -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c d ρ : O} {i j e n m : ℕ}

abbrev Cut {R : Type*} [CommRing R] (a : R) (n : ℕ) := R ⧸ Ideal.span {a^n}
abbrev proj {R : Type*} [CommRing R] (a : R) (n : ℕ) : R →+* Cut a n :=
  Ideal.Quotient.mk (Ideal.span {a^n})

section
variable {S : Type*} [CommRing S] {x y z : S}

theorem vanish : proj x n y = 0 ↔ x^n ∣ y :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem same_cut : proj x n y = proj x n z ↔ x^n ∣ y-z := by
  rw [← vanish,map_sub,sub_eq_zero]

theorem nil (x : S) (n : ℕ) : proj x n x^n = 0 := by rw [← map_pow,vanish]

theorem lift_zero (h : proj x n y = 0) (hz : x^m ∣ z) :
    proj x (n+m) (y*z) = 0 := by
  rw [vanish,pow_add]; exact mul_dvd_mul (vanish.mp h) hz

end

theorem cut_nontrivial (ha : red a = 0) (hn : 0 < n) : Nontrivial (Cut a n) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  rw [Ne,Ideal.span_singleton_eq_top,← residue_ne_zero_iff_isUnit,map_pow,ha,zero_pow hn.ne']
  simp

theorem char5 (ha : red a = 0) (hn : 0 < n) (hd : a^n ∣ 5) : CharP (Cut a n) 5 := by
  let := cut_nontrivial ha hn
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
  rw [← map_natCast (proj a n),vanish,Nat.cast_ofNat]
  exact hd

theorem char25 (h₁ : a^n ∣ 25) (h₂ : ¬ a^n ∣ 5) : CharP (Cut a n) 25 := by
  have h : ringChar (Cut a n) ∣ 25 := by
    apply ringChar.dvd
    rw [← map_natCast (proj a n),vanish,Nat.cast_ofNat]
    exact h₁
  have h' : ¬ringChar (Cut a n) ∣ 5 := by
    rw [← ringChar.spec,← map_natCast (proj a n),vanish,Nat.cast_ofNat]
    exact h₂
  have he : ringChar (Cut a n) = 25 := by
    have ht := Nat.le_of_dvd (by decide : 0 < 25) h
    generalize ringChar (Cut a n) = r at *
    interval_cases r <;> first | rfl | contradiction
  rw [← he]
  exact ringChar.charP _

theorem cut_unit (ha : red a = 0) (hx : a ∣ b) : red b = 0 := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul,ha,zero_mul]

theorem cut_residue (ha : red a = 0) (hn : 0 < n) (he : proj a n b = proj a n c) :
    red b = red c := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact cut_unit ha ((dvd_pow_self _ hn.ne').trans (same_cut.mp he))

theorem char25_of_step (ha : red a = 0) (hn : a ≠ 0) (hd : red d ≠ 0)
    (he : 5 = a^m*d) (h₁ : m < n) (h₂ : n ≤ m+m) : CharP (Cut a n) 25 := by
  apply char25
  · rw [show (25:O) = 5*5 by norm_num,he]
    exact (pow_dvd_pow a h₂).trans (by
      rw [pow_add]
      exact mul_dvd_mul (dvd_mul_right ..) (dvd_mul_right ..))
  rw [he]
  rintro ⟨x,hx⟩
  have hx' : d = a^(n-m)*x := by
    apply mul_left_cancel₀ (pow_ne_zero m hn)
    rw [hx,← mul_assoc,← pow_add,Nat.add_sub_of_le h₁.le]
  apply hd
  rw [hx',map_mul,map_pow,ha,zero_pow (by omega : n-m ≠ 0),zero_mul]

theorem raise_five (he : 5 = a^m*d) (hx : proj a n b = 0) :
    (5:Cut a (n+m))*proj a (n+m) b = 0 := by
  rw [← map_ofNat (proj a (n+m)),mul_comm,← map_mul]
  exact lift_zero hx ⟨d,he⟩

end J2.LogBlock
