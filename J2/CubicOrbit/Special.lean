module

public import J2.CubicOrbit.Collapse
public import J2.OuterFour.Transfer
public import J2.Good.Horner

/-! # Simultaneous reduction of the cubic and the angular ratio -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

open Good IsLocalRing J2.Dense

variable {K : Type*} [Field K] {H G L u N M V : K[X]}
    {t k r a b c d w : K} {O : ValuationSubring K}

theorem identify [CharP K 61] (hb : Balance (1-X) H G L) :
    reflect 3 H = Data.cubic (H.coeff 1) := by
  have h := Data.holds hb
  ext i
  by_cases hi : i ≤ 3
  · rw [coeff_reflect,revAt_le hi]
    interval_cases i <;>
      norm_num [Data.cubic,hb.h0,Data.last_eq h,Data.middle_eq h,
        coeff_C,coeff_X_pow,coeff_X,coeff_C_mul]
  have hd : (reflect 3 H).natDegree ≤ 3 := natDegree_reflect_le.trans (max_le le_rfl hb.dh)
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt ((Data.cubic_degree _).trans_lt (by omega))]

theorem projection [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 61]
    (h : Mother H 3) :
    ∃ x : ResidueField O, val x Data.modulus = 0 ∧ RedPoly O H (Data.cubic x) := by
  obtain ⟨H',G',L',hh,hb⟩ := specialize (O := O) h
  rw [identify hb] at hh
  exact ⟨_,Data.primary_eq (Data.holds hb),hh⟩

theorem nat_ne [CharP K 61] {i : ℕ} (h : ¬61 ∣ i) : (i:K) ≠ 0 :=
  fun ht => h ((CharP.cast_eq_zero_iff K 61 i).mp ht)

theorem reduce_quartic [CharP (ResidueField O) 61] (h : quartic w = 0) :
    ∃ w', Red O w w' ∧ quartic w' = 0 := by
  let l : List ℤ := [48,-120,435,-440,750]
  have he : Check.Horner.val w l = 0 := by
    norm_num [Check.Horner.val,l]
    unfold quartic at h
    linear_combination h
  have hu : Check.Horner.val (0:ResidueField O) l.reverse ≠ 0 := by
    norm_num [Check.Horner.val,l]
    change (750:ResidueField O) ≠ 0
    simpa using nat_ne (K := ResidueField O) (i := 750) (by decide)
  obtain ⟨z,hz,hv⟩ := Check.Horner.reduce_root he hu
  refine ⟨z,hz,?_⟩
  norm_num [Check.Horner.val,l] at hv
  unfold quartic
  linear_combination hv

theorem reduced_zero [CharP (ResidueField O) 61]
    {x t' k' b' d' : ResidueField O} {U P W Q : Polynomial (ResidueField O)}
    (hx : val x Data.modulus = 0) (hh : RedPoly O H (Data.cubic x))
    (g : Truncation ((X-1)^4*H) u ((X-1)^2*H*V) N M t k r a b c d w)
    (dv : V.natDegree ≤ 10)
    (hk : Red O k k') (ht : Red O t t') (hb : Red O b b') (hd : Red O d d')
    (hu : RedPoly O u U) (hn : RedPoly O N P) (hv : RedPoly O V W) (hm : RedPoly O M Q) :
    k' = 0 ∧ t' = 0 ∧ b' = 0 ∧ d' = 0 ∧ U = 0 ∧ P = 0 ∧ W = 0 ∧ Q = 0 := by
  have hY := (RedPoly.var O).sub (RedPoly.one O)
  have hf : RedPoly O ((X-1)^4*H) (Data.main x) := (hY.pow 4).mul hh
  have hz : RedPoly O ((X-1)^2*H*V) (Data.rest x W) := ((hY.pow 2).mul hh).mul hv
  obtain ⟨h₀,_,hbase⟩ := Data.baseline hx
  have h₁ : (144:ResidueField O) ≠ 0 := by simpa using nat_ne (K := ResidueField O) (i := 144) (by decide)
  have h₂ : (126:ResidueField O) ≠ 0 := by simpa using nat_ne (K := ResidueField O) (i := 126) (by decide)
  have h₃ : (108:ResidueField O) ≠ 0 := by simpa using nat_ne (K := ResidueField O) (i := 108) (by decide)
  obtain ⟨hr,ha,hc⟩ := g.test.base.lift hbase (read_top hf (Red.one O))
    (mul_ne_zero h₁ h₀) (mul_ne_zero h₂ h₀) (mul_ne_zero h₃ h₀)
  obtain ⟨w',hw,hq⟩ := reduce_quartic (O := O) g.test.angle
  exact Data.collapse hx (g.transfer hf hu hz hn hm ht hr ha hb hc hd hk hw hbase hq) (hv.degree dv)

end J2.CubicOrbit
