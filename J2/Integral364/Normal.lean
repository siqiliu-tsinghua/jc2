module

public import J2.Integral364.CountRoots
public import J2.GD.TerminalGap

/-! # Translation, dilation and the normalized angular pair -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

/-- The scalar of a monic angular pair and its first proper quotient coefficient. -/
structure Normal (A B W : K[X]) (J : K) : Prop where
  da : A.natDegree = 9
  db : B.natDegree = 12
  ma : A.Monic
  mb : B.Monic
  low : W.natDegree ≤ 8
  remainder : A ∣ B-W
  source : 3*A*derivative B-4*derivative A*B = C J
  jn : J ≠ 0

theorem Normal.translate (h : Normal A B W J) (z : K) :
    Normal (taylor z A) (taylor z B) (taylor z W) J := by
  refine ⟨by rw [natDegree_taylor,h.da],by rw [natDegree_taylor,h.db],
    by rw [Monic,leadingCoeff_taylor,h.ma.leadingCoeff],
    by rw [Monic,leadingCoeff_taylor,h.mb.leadingCoeff],by rw [natDegree_taylor]; exact h.low,
    ?_,?_,h.jn⟩
  · rw [← map_sub]
    exact map_dvd (taylorAlgHom z) h.remainder
  have ht (f : K[X]) : taylorAlgHom z (derivative f) = derivative (taylorAlgHom z f) := by
    change taylor z (derivative f) = derivative (taylor z f)
    simp [taylor_apply,derivative_comp]
  change 3*taylorAlgHom z A*derivative (taylorAlgHom z B)-
    4*derivative (taylorAlgHom z A)*taylorAlgHom z B = C J
  have hc : taylorAlgHom z (C J) = C J := by change taylor z (C J) = C J; simp
  simpa only [map_mul,map_sub,map_ofNat,ht,hc] using congrArg (taylorAlgHom z) h.source

theorem high_coeff (hw : W.natDegree ≤ 8) (z : K) :
    (taylor z W).coeff 8 = W.coeff 8 := by
  rcases hw.eq_or_lt with he|hl
  · rw [← he,coeff_taylor_natDegree,coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor W z).trans_lt hl),
    coeff_eq_zero_of_natDegree_lt hl]

theorem full_degree (ha : A.natDegree = n) (hm : A.Monic) (hd : d ≠ 0) :
    (resize n d A).natDegree = n ∧ (resize n d A).Monic := by
  have ht : (resize n d A).coeff n = 1 := by
    rw [resize_top _ hd,← ha,coeff_natDegree,hm.leadingCoeff]
  have hx := le_antisymm ((resize_deg A d n).trans ha.le)
    (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
  exact ⟨hx,by rw [Monic,leadingCoeff,hx,ht]⟩

theorem Normal.scale (h : Normal A B W J) (hd : d ≠ 0) :
    Normal (resize 9 d A) (resize 12 d B) (resize 12 d W) (J*d^20) := by
  obtain ⟨da,ma⟩ := full_degree h.da h.ma hd
  obtain ⟨db,mb⟩ := full_degree h.db h.mb hd
  refine ⟨da,db,ma,mb,(resize_deg ..).trans h.low,?_,?_,mul_ne_zero h.jn (pow_ne_zero _ hd)⟩
  · obtain ⟨T,hT⟩ := h.remainder
    refine ⟨C (d^3)*Good.dilate d⁻¹ T,?_⟩
    rw [resize,resize,resize,← mul_sub,← map_sub,hT,map_mul,map_pow,map_pow,map_pow]
    ring
  have he := congrArg (Good.dilate d⁻¹) h.source
  simp only [map_sub,map_mul,map_ofNat,dilate_C] at he
  simp only [resize,derivative_C_mul,Good.derivative_dilate]
  simp only [map_mul,map_pow]
  have hc : C d*C d⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hd,map_one]
  linear_combination C d^21*C d⁻¹*he+C J*C d^20*hc

theorem Normal.energy [CharZero K] (h : Normal A B W J) :
    ∃ E, A^4-B^3 = C J*E ∧ E.natDegree ≤ 16 ∧ Primitive A B E := by
  have hf : EndForm 3 4 3 1 A B 1 J := by
    refine ⟨h.da,h.db,?_,?_,by simp,by simp,by simpa using h.source⟩
    · rw [← show A.natDegree = 3*3 from h.da,coeff_natDegree,h.ma.leadingCoeff,one_pow]
    rw [← show B.natDegree = 4*3 from h.db,coeff_natDegree,h.mb.leadingCoeff,one_pow]
  have ht := (hf.power_gap (by decide) (by decide) (by decide) h.jn).2
  have hu : (A^4-B^3).natDegree ≤ 16 := by
    rw [← neg_sub,natDegree_neg]
    have := h.da
    have := h.db
    omega
  have he : A^4-B^3 = C J*(C J⁻¹*(A^4-B^3)) := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ h.jn,map_one,one_mul]
  exact ⟨_,he,(natDegree_C_mul_le ..).trans hu,Primitive.of_power he h.jn h.source⟩

end J2.Integral364
