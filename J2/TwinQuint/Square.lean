module

public import J2.TwinQuint.Change
public import J2.GD.Jet.Truncate
public import J2.GD.Jet.Agree
public import J2.GD.TerminalGap

/-! # The polynomial part of the square root and the exact drop in the fifth power -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

/-- The polynomial part of the square root at infinity. -/
theorem root (ha : A.Monic) (hd : A.natDegree = 10) :
    ∃ L W : K[X], L.Monic ∧ L.natDegree = 5 ∧ W.natDegree ≤ 4 ∧ A = L^2+W := by
  have hf : (reflect 10 A).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by decide),Nat.sub_zero,
      ← hd,ha.coeff_natDegree]
  obtain ⟨φ,hφ,hφ'⟩ := jet_truncate 1 (by decide : 0 < 2) (by decide : 0 < 6) hf
  let L := reflect 5 φ
  have he : L.coeff 5 = 1 := by
    rw [show L = reflect 5 φ from rfl,coeff_reflect,revAt_le (by decide),Nat.sub_self,
      coeff_zero_eq_eval_zero,hφ.value]
  have hl : L.natDegree ≤ 5 := natDegree_reflect_le.trans (by omega)
  have hd' := natDegree_eq_of_le_of_coeff_ne_zero hl (he.trans_ne one_ne_zero)
  refine ⟨L,A-L^2,monic_of_natDegree_le_of_coeff_eq_one 5 hl he,hd',?_,by ring⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases h : 10 < n
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
      (by rw [hd,natDegree_pow,hd'];omega))
  have hc := hφ.congr.symm.coeff (show 10-n < 6 by omega)
  have hu : φ^2 = reflect 10 (L^2) := by
    rw [pow_two,pow_two,show 10 = 5+5 by rfl,reflect_mul L L hl hl]
    simp [L]
  rw [pow_one,hu,coeff_reflect,coeff_reflect,revAt_le (by omega),show 10-(10-n) = n by omega] at hc
  rw [coeff_sub,hc,sub_self]

omit [CharZero K] in
theorem not_square (hj : j ≠ 0) (h : br 2 5 A B = C j) (hl : L.natDegree = 5)
    (he : A = L^2+W) : W ≠ 0 := by
  intro hw
  have hd : L ∣ C j := by
    rw [← h,he,hw,add_zero,br,derivative_pow]
    norm_num [map_ofNat]
    exact ⟨2*L*derivative B-10*derivative L*B,by ring⟩
  have := natDegree_le_of_dvd hd (C_ne_zero.mpr hj)
  rw [natDegree_C,hl] at this
  omega

theorem power_bound (ha : A.Monic) (hb : B.Monic) (ha' : A.natDegree = 10)
    (hb' : B.natDegree = 25) (hj : j ≠ 0) (h : br 2 5 A B = C j) :
    (B^2-A^5).natDegree = 16 := by
  have he : EndForm 2 5 5 1 A B 1 j :=
    ⟨ha',hb',by rw [one_pow,show 2*5 = 10 by rfl,← ha',ha.coeff_natDegree],
      by rw [one_pow,show 5*5 = 25 by rfl,← hb',hb.coeff_natDegree],
      fun _ _ hn => absurd (one_dvd _) hn,fun _ _ hn => absurd (one_dvd _) hn,h⟩
  have ht := (he.power_gap (by decide) (by decide) (by decide) hj).2
  rw [ha',hb'] at ht
  omega

end J2.TwinQuint
