module

public import J2.ThreeNinetyOne.Eleven.CubicCases

/-! # The first correction to the cubic in both charts -/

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


def correction (K : Type*) [Field K] : K[X] :=
  L 1^3*(2*X^7+X^14+X^21)

def correctionRow (i : ℕ) := 2*binom 22 (i-7)+binom 22 (i-14)+binom 22 (i-21)

theorem baseline :
    ∀ i ∈ Finset.Icc 23 46, 7 ∣ binom 1443 i/7+481*correctionRow i := by
  decide +kernel

theorem correction_coeff (hi : 23 ≤ i) :
    (L (1:K)^19*correction K).coeff i = (correctionRow i:K) := by
  rw [correction,← mul_assoc,← pow_add,show 19+3 = 22 from rfl,mul_add,mul_add,
    show L (1:K)^22*(2*X^7) = C 2*(L 1^22*X^7) by rw [map_ofNat]; ring,coeff_add,
    coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X_pow',coeff_mul_X_pow',
    ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  simp only [lin_coeff,one_pow,mul_one,correctionRow,binom_eq,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat]

theorem correction_low : X^4 ∣ correction K := by
  unfold correction
  apply dvd_mul_of_dvd_right
  apply dvd_add
  · exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _)
      (pow_dvd_pow _ (by decide))
  exact pow_dvd_pow _ (by decide)

theorem correction_degree : (correction K).natDegree ≤ 27 := by
  unfold correction linear
  compute_degree; decide

variable [CharP (ResidueField O) 7] [CharZero K]

omit [CharP (ResidueField O) 7] [CharZero K] in
theorem Basis.seven_div (x : Basis O t p q E P Q) (hE : E ≠ 0) :
    Red O ((7:K)⁻¹*t^21) E⁻¹ := by
  simpa only [mul_inv_rev,inv_pow,inv_inv] using x.seven.inv hE

theorem Basis.constant_term (x : Basis O t p q E P Q) (hE : E ≠ 0)
    (hi : 23 ≤ i) (hi' : i ≤ 48) :
    Red O ((7:K)⁻¹*(cubic p q^481).coeff i) ((binom 1443 i/7:ℕ):ResidueField O) := by
  rw [cubic_coeff p q (by omega),Finset.mul_sum]
  have hh (a : ℕ × ℕ) (ha : size a ≤ 22) :=
    low_orders i (Finset.mem_Icc.mpr ⟨hi,hi'⟩) a ((mem_triangle a).mpr ha)
  apply red_sum_single ((mem_triangle (0,0)).mpr (by simp [size]))
  · intro a _ hn
    have hw : 21 < weight7 (entry 481 i) a := by
      by_cases h : size a ≤ 22
      · have hz : 0 < size a := by
          obtain ⟨k,j⟩ := a
          simp only [ne_eq,Prod.mk.injEq] at hn
          unfold size
          omega
        rw [weight7,order7]
        split
        · omega
        rw [ite_eq_left (hh a h)]
        omega
      unfold weight7
      omega
    have hv := (x.seven_div hE).mul (x.monomial (entry 481 i) a hw.le)
    rw [leadingRow,ite_eq_right hw.ne',Nat.cast_zero,zero_mul,zero_mul,zero_mul,mul_zero] at hv
    have ht := x.nz
    convert hv using 1
    field_simp
  have he : entry 481 i (0,0) = binom 1443 i := by simp [entry,size,binom]
  have hd := hh (0,0) (by decide)
  rw [he] at hd
  have hm := congrArg (Nat.cast : ℕ → K) (Nat.mul_div_cancel' hd)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  rw [he,show ((0,0):ℕ × ℕ).1 = 0 from rfl,show ((0,0):ℕ × ℕ).2 = 0 from rfl,
    pow_zero,pow_zero,mul_one,mul_one,← hm,inv_mul_cancel_left₀ (by norm_num : (7:K) ≠ 0)]
  exact Red.nat _ _

omit [CharZero K] in
theorem baseline_eq (hi : 23 ≤ i) (hi' : i ≤ 46) :
    ((binom 1443 i/7:ℕ):ResidueField O)+
      (((481:ℕ):Polynomial (ResidueField O))*(L 1^3)^480*correction _).coeff i = 0 := by
  let A := L (1:ResidueField O)
  have ha : Agree 49 ((A^3)^480) (A^19) := by
    rw [← pow_mul,show 3*480 = 19+49*29 from rfl,pow_add,pow_mul]
    have he : Agree 49 (A^49) 1 := by
      rw [Agree,show A^49 = 1+C ((1:ResidueField O)^49)*X^49 from line_pow _,
        add_sub_cancel_left]
      exact dvd_mul_left _ _
    simpa only [one_pow,mul_one] using (Agree.refl (A^19)).mul (he.pow 29)
  rw [← map_natCast C 481,mul_assoc,coeff_C_mul,
    (ha.mul (Agree.refl _)).coeff (by omega : i < 49),correction_coeff hi,
    ← Nat.cast_mul,← Nat.cast_add,CharP.cast_eq_zero_iff _ 7]
  exact baseline _ (Finset.mem_Icc.mpr ⟨hi,hi'⟩)

theorem Chart.first_gap (y : Chart O f g p q) (hi : 23 ≤ i) (hi' : i ≤ 48) :
    Red O ((7:K)⁻¹*(g^481).coeff i) 0 := by
  obtain ⟨w,W,hw,he⟩ := y.gap
  rw [he.coeff (by omega),coeff_add,coeff_eq_zero_of_natDegree_lt (y.df.trans_lt
    (by omega)),zero_add,← map_ofNat C 343,coeff_C_mul,
    show (7:K)⁻¹*(343*w.coeff i) = (49:K)*w.coeff i by field_simp; ring]
  simpa using (red_mod O 49).mul (hw.coeff i)

theorem Chart.first_correction (y : Chart O f g p q) (x : Basis O t p q E P Q) (hE : E ≠ 0)
    (hr : RedPoly O (C (7:K)⁻¹*(g-cubic p q)) R) : R = correction _ := by
  apply sub_eq_zero.mp
  apply injective_high
  · refine (natDegree_sub_le _ _).trans (max_le ?_ correction_degree)
    apply hr.degree
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le y.dg ?_))
    unfold cubic linear
    compute_degree; decide
  · refine dvd_sub ?_ correction_low
    exact X_pow_dvd_iff.mpr fun i hi => (hr.coeff i).of_eq_zero (by
      rw [coeff_C_mul,coeff_sub,y.low.coeff hi,sub_self,mul_zero])
  intro i hi hi'
  have hd := red_scaled_pow y.large (red_cubic y.left y.right) hr 481
  have he := (x.constant_term hE hi (by omega : i ≤ 48)).add (hd.coeff i)
  have ha := he.eq (y.first_gap hi (by omega)) (by rw [coeff_C_mul,coeff_sub]; ring)
  rw [mul_sub,coeff_sub]
  exact sub_eq_zero.mpr (add_left_cancel (ha.trans (baseline_eq hi hi').symm))

end DoublePlus

end J2.ThreeNinetyOne.Eleven
