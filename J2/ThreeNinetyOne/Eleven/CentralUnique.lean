module

public import J2.ThreeNinetyOne.Eleven.CentralTaylor
public import J2.ThreeNinetyOne.Eleven.CentralCheck

/-! # The high rows determine the second correction uniquely -/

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

omit [CharP (ResidueField O) 7] in
theorem scaled_multiple (hn : 7 ∣ n) (hb : Red O b 0) :
    Red O ((49:K)⁻¹*(7*((n:K)*b))) 0 := by
  obtain ⟨r,rfl⟩ := hn
  rw [Nat.cast_mul,Nat.cast_ofNat,show (49:K)⁻¹*(7*(7*r*b)) = r*b by field_simp; ring]
  simpa only [mul_zero] using (Red.nat O r).mul hb

theorem scaled_cube (hn : 343 ∣ n) : Red O ((49:K)⁻¹*(n:K)) 0 := by
  obtain ⟨r,rfl⟩ := hn
  rw [Nat.cast_mul,Nat.cast_ofNat,show (49:K)⁻¹*(343*r) = 7*r by field_simp; ring]
  simpa using (red_mod O 7).mul (Red.nat O r)

theorem ref_gap (hb : Red O b 0) (hc : Red O c 0) (hi : 23 ≤ i) (hi' : i ≤ 48) :
    Red O ((49:K)⁻¹*(reference b c^481).coeff i) 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := rows_correct i (Finset.mem_Icc.mpr ⟨hi,hi'⟩)
  have ht := (scaled_cube (O:=O) h₀).add ((scaled_multiple h₁ hb).add (scaled_multiple h₂ hc))
  rw [zero_add,zero_add,← mul_add,← mul_add,← mul_add] at ht
  have hr := (ref_approx hb hc 481).coeff i
  rw [coeff_C_mul,coeff_sub,coeff_zero,prediction_coeff] at hr
  have hh := hr.add ht
  rwa [add_zero,← mul_add,sub_add_cancel] at hh

theorem Chart.second_gap (y : Chart O f g p q) (hi : 23 ≤ i) (hi' : i ≤ 48) :
    Red O ((49:K)⁻¹*(g^481).coeff i) 0 := by
  obtain ⟨w,W,hw,he⟩ := y.gap
  rw [he.coeff (by omega),coeff_add,coeff_eq_zero_of_natDegree_lt (y.df.trans_lt
    (by omega)),zero_add,← map_ofNat C 343,coeff_C_mul,
    show (49:K)⁻¹*(343*w.coeff i) = (7:K)*w.coeff i by field_simp; ring]
  simpa using (red_mod O 7).mul (hw.coeff i)

theorem Chart.unique (y : Chart O f g p q)
    (hb : Red O b 0) (hc : Red O c 0) (hl : Agree 4 (reference b c) (cubic p q))
    (hd : Red O (d*49) a) (hR : RedPoly O (C d*(g-reference b c)) R) : R = 0 := by
  have he := red_scaled_pow y.large (ref_red hb hc) hR 481
  apply injective_high
  · apply hR.degree
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le y.dg (reference_degree b c)))
  · apply X_pow_dvd_iff.mpr
    intro i hi
    apply (hR.coeff i).of_eq_zero
    rw [coeff_C_mul,coeff_sub,y.low.coeff hi,hl.coeff hi,sub_self,mul_zero]
  intro i hi hi'
  have hv := hd.mul ((y.second_gap hi (by omega : i ≤ 48)).sub (ref_gap hb hc hi (by omega)))
  rw [sub_zero,mul_zero] at hv
  apply (he.coeff i).eq hv
  rw [coeff_C_mul,coeff_sub,← mul_sub]
  field_simp

theorem Chart.precision [IsAlgClosed K] (y : Chart O f g p q)
    (hp : Red O ((7:K)⁻¹*p) 4) (hq : Red O ((7:K)⁻¹*q) 3) :
    ∃ b c, Red O b 0 ∧ Red O c 0 ∧
      RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0 := by
  have hb := hp.sub (Red.ofNat O 4)
  have hc := hq.sub (Red.ofNat O 3)
  rw [sub_self] at hb hc
  obtain ⟨R,hR⟩ := bound_poly (show (49:K) ≠ 0 by norm_num) _
    (fun d R hd hr => y.unique hb hc (reference_low p q) hd hr)
  have hd : Red O ((49:K)⁻¹*49) 1 := by rw [inv_mul_cancel₀ (by norm_num)]; exact Red.one O
  rw [y.unique hb hc (reference_low p q) hd hR] at hR
  exact ⟨_,_,hb,hc,hR⟩

theorem read_power (hg : RedPoly O g (L 1^3))
    (hb : Red O b 0) (hc : Red O c 0)
    (hr : RedPoly O (C (49:K)⁻¹*(g-reference b c)) 0) (n : ℕ) :
    RedPoly O (C (49:K)⁻¹*(g^n-prediction n b c)) 0 := by
  have hz := (red_scaled_pow hg (ref_red hb hc) hr n).add (ref_approx hb hc n)
  rwa [mul_zero,zero_add,← mul_add,sub_add_sub_cancel] at hz

end DoublePlus

end J2.ThreeNinetyOne.Eleven
