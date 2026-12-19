module

public import J2.ThreeEightyFour.TripleFive

/-! # The local coordinate at infinity has order one in both cases -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial GD.Triples

variable {K : Type*} [Field K] [CharZero K]
    {A H L T R : K[X]} {c α : K}

omit [CharZero K] in
theorem loss_seven {P Q : K[X]} (hp : P.Monic) (hq : Q.Monic)
    (dp : P.natDegree = 7) (dq : Q.natDegree = 7) : (P-Q).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub]
  rcases (show 7 ≤ i from hi).eq_or_lt with rfl|hh
  · rw [← dp,coeff_natDegree,hp.leadingCoeff,dp,← dq,coeff_natDegree,hq.leadingCoeff,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (dp.trans_lt hh),
      coeff_eq_zero_of_natDegree_lt (dq.trans_lt hh),sub_zero]

def cubicPart (L D : K[X]) :=
  C (10:K)*L^3+D*(C (10:K)*L^2+D*(C (5:K)*L+D))

theorem cubic_part_degree {D : K[X]} (hl : L.natDegree = 7) (hd : D.natDegree ≤ 6) :
    (cubicPart L D).natDegree = 21 := by
  have h₁ : (C (5:K)*L+D).natDegree ≤ 7 := natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le ..).trans hl.le) (by omega)
  have h₂ : (C (10:K)*L^2+D*(C (5:K)*L+D)).natDegree ≤ 14 := by
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le ..).trans (by rw [natDegree_pow,hl])
    exact natDegree_mul_le.trans (by omega)
  have h₃ : (C (10:K)*L^3).natDegree = 21 := by
    rw [natDegree_C_mul (by norm_num : (10:K) ≠ 0),natDegree_pow,hl]
  rw [cubicPart,natDegree_add_eq_left_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega)),h₃]

namespace System
variable (h : System 6 A H L T R c α)
include h

omit [CharZero K] in
theorem lengths : A.natDegree = 6 ∧ H.natDegree = 2 ∧ L.natDegree = 7 := by
  have := h.dl
  have := h.dh
  exact ⟨h.da,by omega,by omega⟩

omit [CharZero K] in
theorem constant_direction (ht : T = 1) : R.natDegree = 1 := by
  have he := h.split
  rw [ht,one_pow,mul_one] at he
  have hd : C α*L = H-A*R := by rw [he];ring
  have hh := natDegree_sub_le H (A*R)
  rw [← hd,natDegree_C_mul h.an,h.lengths.2.2] at hh
  have := natDegree_mul_le (p := A) (q := R)
  have := h.lengths
  have := h.rd
  omega

omit [CharZero K] in
theorem linear_difference (ht : T.natDegree = 1) : (A*T-L).natDegree ≤ 6 :=
  loss_seven (h.ma.mul h.mt) h.ml (by rw [h.ma.natDegree_mul h.mt,h.da,ht]) h.lengths.2.2

omit [CharZero K] in
theorem coordinate (ht : T.natDegree = 1) : ∃ s, R-C (1-α)*T = C s := by
  let B := R-C (1-α)*T
  have he : A*B = H*T^5-A*T+C α*(A*T-L) := by
    unfold B
    rw [h.split,map_sub,map_one]
    ring
  have hp := loss_seven (h.mh.mul (h.mt.pow 5)) (h.ma.mul h.mt)
    (by rw [h.mh.natDegree_mul (h.mt.pow 5),natDegree_pow,h.lengths.2.1,ht])
    (by rw [h.ma.natDegree_mul h.mt,h.da,ht])
  have hb : (A*B).natDegree ≤ 6 := by
    rw [he]
    exact natDegree_add_le_of_degree_le hp ((natDegree_C_mul_le ..).trans (h.linear_difference ht))
  by_cases hz : B = 0
  · exact ⟨0,hz.trans (map_zero C).symm⟩
  rw [natDegree_mul h.ma.ne_zero hz,h.da] at hb
  exact ⟨_,eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)⟩

omit [CharZero K] in
theorem tangent {s : K} (he : R-C (1-α)*T = C s) :
    T^5*(A^5-H*L^4)+C s*A*L^4 =
      (A*T-L)*(C (α+4)*L^4+(A*T-L)*cubicPart L (A*T-L)) := by
  rw [cubicPart,← he,map_sub,map_one,map_add]
  norm_num [map_ofNat]
  linear_combination -L^4*h.split

theorem linear_direction (ht : T.natDegree = 1) :
    ∃ s : K, s ≠ 0 ∧ R-C (1-α)*T = C s ∧ (A*T-L).natDegree = 6 := by
  obtain ⟨s,hs⟩ := h.coordinate ht
  let D := A*T-L
  let B := C (α+4)*L^4+D*cubicPart L D
  have hd : D.natDegree ≤ 6 := h.linear_difference ht
  have hw := cubic_part_degree h.lengths.2.2 hd
  have hb : (D*cubicPart L D).natDegree ≤ 27 := natDegree_mul_le.trans (by omega)
  have hB : B.natDegree ≤ 28 := natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le ..).trans (by rw [natDegree_pow,h.lengths.2.2])) (by omega)
  have he : T^5*(A^5-H*L^4)+C s*A*L^4 = D*B := h.tangent hs
  have hg : (T^5*(A^5-H*L^4)).natDegree = 21 := by
    rw [natDegree_mul (pow_ne_zero _ h.mt.ne_zero) h.gap.1,natDegree_pow,ht]
    have := h.gap.2
    omega
  have hn : s ≠ 0 := by
    intro h₀
    rw [h₀,map_zero,zero_mul,zero_mul,add_zero] at he
    rw [he] at hg
    have hv : D*B ≠ 0 := by intro hz;rw [hz,natDegree_zero] at hg;contradiction
    have hd' := left_ne_zero_of_mul hv
    rw [natDegree_mul hd' (right_ne_zero_of_mul hv)] at hg
    have hp : T ∣ D := by
      have hr : R = C (1-α)*T := sub_eq_zero.mp (hs.trans (by rw [h₀,map_zero]))
      have hl : T ∣ L := by
        refine ⟨C α⁻¹*(H*T^4-A*C (1-α)),?_⟩
        have ht := h.split
        rw [hr] at ht
        have hi : C α⁻¹*C α = 1 := by rw [← map_mul,inv_mul_cancel₀ h.an,map_one]
        linear_combination -C α⁻¹*ht-L*hi
      exact dvd_sub (dvd_mul_left _ _) hl
    have hh := natDegree_le_of_dvd hp hd'
    rw [ht] at hh
    by_cases ha : α+4 = 0
    · have hl : cubicPart L D ≠ 0 := by intro hz;rw [hz,natDegree_zero] at hw;contradiction
      unfold B at hg
      rw [ha,map_zero,zero_mul,zero_add,natDegree_mul hd' hl] at hg
      omega
    have hm : (C (α+4)*L^4).natDegree = 28 := by
      rw [natDegree_C_mul ha,natDegree_pow,h.lengths.2.2]
    unfold B at hg
    rw [natDegree_add_eq_left_of_natDegree_lt (hb.trans_lt (by omega)),hm] at hg
    omega
  have hl : (C s*A*L^4).natDegree = 34 := by
    rw [mul_assoc,natDegree_C_mul hn,h.ma.natDegree_mul (h.ml.pow 4),
      natDegree_pow,h.da,h.lengths.2.2]
  have hv := natDegree_mul_le (p := D) (q := B)
  rw [← he,natDegree_add_eq_right_of_natDegree_lt (hg.trans_lt (by omega)),hl] at hv
  exact ⟨s,hn,hs,show D.natDegree = 6 by omega⟩

end System

end J2.ThreeEightyFour.TripleColumn
