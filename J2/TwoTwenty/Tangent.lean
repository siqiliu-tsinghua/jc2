module

public import J2.TwoTwenty.Variation

/-! # The first variation is an exact polynomial identity of degree at most 24 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K E : Type*} [Field K] [Field E] {A : ValuationSubring K}
  {F G U P Q : Polynomial A} {φ : A →+* E} {e : A} {d : K}

local notation "D" => (1+X:Polynomial E)

theorem cancel_six {R : Type*} [CommRing R] (u p q : R) :
    u^6*(3*q-4*u^25*p) = 3*u^6*q-4*u^31*p := by ring

theorem Variation.adjusted [CharP E 31] (h : Variation φ F G U d e P Q) :
    GD.Agree 31 (3*D^6*(Q.map φ)-4*P.map φ)
      (C (φ e)*(D^13*(binomial A).map φ)) := by
  have hv := (GD.Agree.refl (D^6)).mul h.reduced
  rw [cancel_six,← mul_assoc (D^6) (C (φ e)*_),mul_left_comm _ (C (φ e)),← pow_add,
    mul_assoc (C (φ e))] at hv
  refine GD.Agree.trans ?_ hv
  have he := ((GD.Agree.refl (4 : Polynomial E)).mul
    (pow31 (k := D) (by simp))).mul (GD.Agree.refl (P.map φ))
  rw [mul_one] at he
  exact (GD.Agree.refl _).sub he.symm

theorem Variation.short (h : Variation φ F G U d e P Q) :
    (3*D^6*(Q.map φ)-4*P.map φ).natDegree ≤ 24 := by
  obtain ⟨hp,hq⟩ := h.bounds
  have hn := natDegree_C_mul_le (3:E) (D^6)
  have ht := natDegree_C_mul_le (4:E) (P.map φ)
  rw [map_ofNat,one_add_degree] at hn
  rw [map_ofNat] at ht
  apply (natDegree_sub_le ..).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add hn (natDegree_map_le.trans hq)))
    (ht.trans (natDegree_map_le.trans (hp.trans (by decide))))

variable [CharP E 31]

theorem Variation.error [CharZero K] (h : Variation φ F G U d e P Q) : φ e = 0 := by
  have hh := h.adjusted.coeff (by decide : 25 < 31)
  rw [coeff_eq_zero_of_natDegree_lt (h.short.trans_lt (by decide : 24 < 25)),coeff_C_mul,
    binomial_25_map] at hh
  apply (mul_eq_zero.mp hh.symm).resolve_right
  rw [← Nat.cast_ofNat]
  exact Good.natCast_nonzero (by decide) (by decide)

theorem Variation.exact [CharZero K] (h : Variation φ F G U d e P Q) :
    3*D^6*(Q.map φ) = 4*P.map φ := by
  have hh := h.adjusted
  rw [h.error,map_zero,zero_mul] at hh
  exact sub_eq_zero.mp (short_equal hh (h.short.trans_lt (by decide))
    (by rw [natDegree_zero]; decide))

structure Direction (q : Polynomial E) : Prop where
  nz : q ≠ 0
  small : q.natDegree ≤ 7
  start : X^2 ∣ q

theorem Variation.direction [CharZero K] (h : Variation φ F G U d e P Q) :
    Direction (Q.map φ) := by
  have he := h.exact
  have hn : (3:E) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact Good.natCast_nonzero (by decide) (by decide)
  have hm : (4:E) ≠ 0 := by
    rw [← Nat.cast_ofNat]; exact Good.natCast_nonzero (by decide) (by decide)
  have hq : Q.map φ ≠ 0 := by
    intro hq
    rw [hq,mul_zero,eq_comm,← map_ofNat C 4,mul_eq_zero] at he
    exact (h.active.resolve_left (not_ne_iff.mpr h.error)).elim
      (fun ht => ht (he.resolve_left (C_ne_zero.mpr hm))) (fun ht => ht hq)
  refine ⟨hq,?_,?_⟩
  · have ht := congrArg natDegree he
    have hd : D^6 ≠ 0 := by
      intro hh
      have hw := one_add_degree (R := E) 6
      rw [hh,natDegree_zero] at hw
      contradiction
    rw [← map_ofNat C 3,← map_ofNat C 4,mul_assoc,
      natDegree_C_mul hn,natDegree_C_mul hm,natDegree_mul hd hq,one_add_degree] at ht
    have hp : (P.map φ).natDegree ≤ 13 := natDegree_map_le.trans h.bounds.1
    omega
  · have hp : X^2 ∣ P.map φ := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      interval_cases i <;> rw [coeff_map] <;> simp [h.low.1,h.low.2.1]
    apply (GD.xpow_cancel (f := 3*D^6) (by simpa using hn)).mp
    rw [he]
    exact dvd_mul_of_dvd_right hp _

end J2.TwoTwenty
