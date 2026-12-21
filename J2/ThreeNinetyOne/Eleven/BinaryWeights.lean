module

public import J2.ThreeNinetyOne.Eleven.Binary

/-! # Three small ranges of binomial coefficients at seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}

def amplitude (i : ℕ) := i * (weight 259 0 i 0/49) % 7

set_option maxHeartbeats 1600000 in
theorem quadratics :
    (∀ i ∈ Finset.Icc 28 48, ∀ k ∈ Finset.range 14, 7 ∣ weight 38 0 i k) ∧
    weight 38 0 48 14 % 7 = 3 := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem fifths :
    ∀ i ∈ Finset.Icc 39 41, ∀ k ∈ Finset.range 15, 7 ∣ weight 185 1 i k := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem sevenths :
    (∀ i ∈ Finset.Icc 39 41, ∀ k ∈ Finset.range 21, 2*k ≤ i → 49 ∣ weight 259 0 i k) ∧
    amplitude 39 = 2 ∧ amplitude 40 = 5 ∧ amplitude 41 = 2 := by decide +kernel

variable [CharP (ResidueField O) 7]

theorem red_mod (O : ValuationSubring K) [CharP (ResidueField O) 7] (n : ℕ) :
    Red O (n:K) ((n%7:ℕ):ResidueField O) := by
  rw [CharP.cast_eq_mod (ResidueField O) 7 n |>.symm]
  exact Red.nat _ _

theorem quad_gap (hb : Red O b 1) (hp : Red O p 0)
    (h₇ : Red O (d*7) 0) (h₁₄ : Red O (d*p^14) y)
    (hi : 28 ≤ i) (hi' : i ≤ 48) :
    Red O (d*((quad b p)^38).coeff i) (((weight 38 0 i 14 % 7:ℕ):ResidueField O)*y) := by
  have hc := quad_coeff b p (show i/2 ≤ 38 by omega) 0
  rw [pow_zero,one_mul] at hc
  rw [hc,Finset.mul_sum]
  apply red_sum_single (j := 14) (Finset.mem_range.mpr (by omega))
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hl|hr
    · exact red_lower hb hp h₇ (quadratics.1 i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
        k (Finset.mem_range.mpr hl)) _ _
    exact red_upper hb hp h₁₄ hr _ _
  have ht := ((red_mod O (weight 38 0 i 14)).mul (hb.pow (i-2*14))).mul h₁₄
  rw [one_pow,mul_one,show (weight 38 0 i 14:K)*b^(i-2*14)*(d*p^14) =
    d*((weight 38 0 i 14:K)*b^(i-2*14)*p^14) by ring] at ht
  exact ht

variable [CharZero K]

theorem fifth_gap (hb : Red O b 1) (hp : Red O p 0) (h₁₄ : Red O ((7:K)⁻¹*p^14) y)
    (hi : 39 ≤ i) (hi' : i ≤ 41) :
    Red O ((7:K)⁻¹*(L b*quad b p^185).coeff i) 0 := by
  have hc := quad_coeff b p (show i/2 ≤ 185 by omega) 1
  rw [pow_one] at hc
  rw [hc,Finset.mul_sum]
  apply red_sum_zero
  intro k _ 
  by_cases hk : 14 < k
  · exact red_upper hb hp h₁₄ hk _ _
  obtain ⟨r,hr⟩ := fifths i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) k
    (Finset.mem_range.mpr (by omega))
  rw [hr,Nat.cast_mul,Nat.cast_ofNat,show (7:K)⁻¹*(7*(r:K)*b^(i-2*k)*p^k) =
    (r:K)*b^(i-2*k)*p^k by field_simp]
  have hu := ((Red.nat O r).mul (hb.pow (i-2*k))).mul (hp.pow k)
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have hz : 7 ∣ r := by
      have he : 49 ∣ weight 185 1 i 0 := by
        interval_cases i <;> decide +kernel
      omega
    rwa [(CharP.cast_eq_zero_iff (ResidueField O) 7 r).mpr hz,zero_mul,zero_mul] at hu
  rwa [zero_pow hk.ne',mul_zero] at hu

theorem seventh_gap (hb : Red O b 1) (hp : Red O p 0) (hi : 39 ≤ i) (hi' : i ≤ 41) :
    Red O ((49:K)⁻¹*i*((quad b p)^259).coeff i) (amplitude i) := by
  have hc := quad_coeff b p (show i/2 ≤ 259 by omega) 0
  rw [pow_zero,one_mul] at hc
  rw [hc,Finset.mul_sum]
  have hw (k : ℕ) (hk : k ∈ Finset.range (i/2+1)) :
      (49:K)⁻¹*i*((weight 259 0 i k:K)*b^(i-2*k)*p^k) =
      ((i*(weight 259 0 i k/49):ℕ):K)*b^(i-2*k)*p^k := by
    have := Finset.mem_range.mp hk
    obtain ⟨r,he⟩ := sevenths.1 i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
      k (Finset.mem_range.mpr (by omega)) (by omega)
    rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 49),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  apply red_sum_single (j := 0) (Finset.mem_range.mpr (by omega))
  · intro k hk hn
    rw [hw _ hk]
    simpa only [zero_pow hn,mul_zero] using
      (((Red.nat O (i*(weight 259 0 i k/49))).mul (hb.pow (i-2*k))).mul (hp.pow k))
  rw [hw _ (Finset.mem_range.mpr (by omega)),pow_zero,mul_one]
  simpa only [amplitude,one_pow,mul_one] using (red_mod O (i*(weight 259 0 i 0/49))).mul (hb.pow (i-2*0))

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
