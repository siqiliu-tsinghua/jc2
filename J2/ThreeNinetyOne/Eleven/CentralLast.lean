module

public import J2.ThreeNinetyOne.Eleven.CentralFront

/-! # The high coefficient column in the central case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


variable [CharP (ResidueField O) 7] [CharZero K]

theorem high_error
    (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) (hg : Agree 49 (h^5) g)
    (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0)
    (hi : i < 5) (hj : j < i+1) :
    Red O ((49:K)⁻¹*((far h (i-j)-j*upper h (i-j))-(highTerm i j:K))) 0 := by
  obtain ⟨_,ht⟩ := central_last i (Finset.mem_range.mpr hi)
  obtain ⟨_,hd,hl,hu⟩ := ht j (Finset.mem_range.mpr hj)
  have hv := (Red.nat O (highFactor i j)).mul
    (high_read hh h₀ hg hb hc hr (by omega) hl hu)
  rw [mul_zero] at hv
  have hm := congrArg (Nat.cast : ℕ → K) (Nat.mul_div_cancel' hd)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  have he := far_coeff h (i-j)
  have hE : far h (i-j) = 7⁻¹*((39+((i-j:ℕ):K))*upper h (i-j)) := by
    rw [he,inv_mul_cancel_left₀ (by norm_num)]
  convert hv using 1
  rw [hE,highTerm,Nat.cast_mul,highFactor,Nat.cast_sub (by omega : 7*j ≤ 39+(i-j)),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,← hm,upper]
  ring

omit [CharP (ResidueField O) 7] in
theorem low_error {l : K}
    (hb : Red O b 0) (hc : Red O c 0)
    (hv : Red O ((49:K)⁻¹*(l-((n:K)+7*((k:K)*b+(m:K)*c)))) 0) :
    Red O ((7:K)⁻¹*(l-(n:K))) 0 := by
  have hw := ((Red.ofNat O 7).mul hv).add
    (((Red.nat O k).mul hb).add ((Red.nat O m).mul hc))
  simp only [mul_zero,add_zero] at hw
  convert hw using 1
  ring

theorem last_summand
    (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) (hg : Agree 49 (h^5) g)
    (hg' : RedPoly O g (L 1^3)) (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0)
    (hi : i < 5) (hj : j < i+1) :
    Red O ((49:K)⁻¹*(h.coeff j*(far h (i-j)-j*upper h (i-j))-
      (value 1921 j:K)*(highTerm i j:K))) 0 := by
  have hn := (central_last _ (Finset.mem_range.mpr hi)).2 _ (Finset.mem_range.mpr hj) |>.1
  obtain ⟨r,hR⟩ := hn
  have ht := high_error hh h₀ hg hb hc hr hi hj
  have hl := low_error hb hc (low_read hh h₀ hg hg' hb hc hr (by omega : j < 49))
  have hv := ((hh.coeff j).mul ht).add ((Red.nat O r).mul hl)
  rw [mul_zero,mul_zero,zero_add] at hv
  convert hv using 1
  rw [hR,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem central_fifth
    (hh : RedPoly O h H) (h₀ : h.coeff 0 = 1) (hg : Agree 49 (h^5) g)
    (hg' : RedPoly O g (L 1^3)) (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0)
    (i : ℕ) (hi : i < 5) :
    Red O (factor 7⁻¹ i*7⁻¹*lastColumn h i) (centralZ i:ResidueField O) := by
  obtain ⟨he,hn,hd⟩ := factor_modulus (K:=K) i 3
  rw [show factor (7:K)⁻¹ 3 = 7⁻¹ from rfl] at he
  rw [← he]
  apply reduce_value hn hd (central_last i (Finset.mem_range.mpr hi)).1
  rw [Int.cast_natCast]
  simp only [lastColumn,lastValue,total_eq,Nat.cast_sum,Nat.cast_mul,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  exact red_sum_zero fun _ hj => last_summand hh h₀ hg hg' hb hc hr hi (Finset.mem_range.mp hj)

end DoublePlus

end J2.ThreeNinetyOne.Eleven
