module

public import J2.ThreeEightyFour.AtlasAxisFifth

/-! # Nonvanishing of the sixth order on the axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}


theorem axis_residue (hs : Bound axisFour S (-8)) (hu : Bound axisFour U (-7))
    (hv : Bound axisFour V (-7)) (he : U^2-S*V = x K^9*D) :
    Bound axisFour (residueFour S U V D) (-21) ∧
      (band axisFour (-21) (residueFour S U V D)).coeff 5 = 0 := by
  obtain ⟨hd,hU,hD⟩ := axis_five hs hu hv he
  have hb : Bound axisFour (9*V^2-36*(U*D)) (-12) := by
    rw [← map_ofNat (C : K →+* Plane K) 9,← map_ofNat (C : K →+* Plane K) 36]
    exact (((hv.pow 2).C_mul _).mono (by decide)).sub ((hu.mul hd).C_mul _)
  rw [residueFour,mul_assoc 12,mul_assoc 36]
  constructor
  · rw [← map_ofNat (C : K →+* Plane K) 4,← map_ofNat (C : K →+* Plane K) 12]
    exact (((hu.pow 3).C_mul _).sub (((hs.pow 2).mul hd).C_mul _)).add
      (((bound_x K axisFour).pow 9).mul hb)
  have hS : (band axisFour (-8) S).natDegree ≤ 2 := by
    apply band_le
    intro m _ hm
    rw [wt_inward] at hm
    omega
  rw [map_add,map_sub,band_shift hb 9 (by decide),map_sub,
    ← map_ofNat (C : K →+* Plane K) 4,← map_ofNat (C : K →+* Plane K) 12,
    ← map_ofNat (C : K →+* Plane K) 9,← map_ofNat (C : K →+* Plane K) 36,
    band_C,band_C,band_C,band_C,band_lower (hv.pow 2) (by decide),
    band_power hu 3 (by decide),band_prod (hs.pow 2) hd (by decide),
    band_power hs 2 (by decide),band_prod hu hd (by decide),mul_zero,zero_sub]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  apply Nat.lt_succ_of_le
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_pow,hU]; decide)
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_pow,hD]; omega)
  · rw [Polynomial.natDegree_neg]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact Polynomial.natDegree_mul_le.trans (by rw [hU,hD]; decide)

variable [CharZero K]

theorem Pieces.axis_nonzero (h : Pieces P Q S U V D z v d) (p : Axial P Q T z)
    (hs : Bound axisFour (subst (x K) T S) (-8)) (hu : Bound axisFour (subst (x K) T U) (-7))
    (hv : Bound axisFour (subst (x K) T V) (-7)) : False := by
  have hh := congrArg (subst (x K) T) h.det
  simp only [map_sub,map_mul,map_pow,subst_x] at hh
  obtain ⟨ht,he⟩ := axis_residue hs hu hv hh
  have hn := h.norm.fifth h.zn h.vn p.straight
  have hz := congrArg (subst (x K) T) h.expansion
  rw [map_mul,map_ofNat,map_mul (subst (x K) T) (x K^27),map_pow,subst_x] at hz
  have hl : subst (x K) T (residueFour S U V D) = residueFour (subst (x K) T S)
      (subst (x K) T U) (subst (x K) T V) (subst (x K) T D) := by
    simp only [residueFour,map_mul,map_pow,map_sub,map_add,map_ofNat,subst_x]
  rw [hl,← map_ofNat (C : K →+* Plane K) 4] at hz
  have hm := congrArg (band axisFour (-48)) hz
  rw [band_C,band_shift ht 27 (by decide)] at hm
  have hw := congrArg (fun p : K[X] => p.coeff 5) hm
  simp only [Polynomial.coeff_C_mul,he] at hw
  exact (mul_ne_zero (by norm_num : (4:K) ≠ 0) hn) hw

theorem Reduced.axial_m (h : Reduced P Q S I M D N F z v d e) (p : Axial P Q T z) (hm : Bound axisFour (subst (x K) T M) (-7)) : False := by
  obtain ⟨hs,hi,_⟩ := h.near_bounds p
  apply h.data.raw.axis_nonzero p hs
  · rw [map_mul,subst_C]
    exact hi.C_mul _
  · rw [map_mul,subst_C]
    exact hm.C_mul _

theorem Reduced.axial_f_exact (h : Reduced P Q S I M D N F z v d e) (p : Axial P Q T z)
    (hf : Bound axisFour (subst (x K) T F) (-3)) : False := by
  obtain ⟨hs,hi,_⟩ := h.near_bounds p
  have hh := h.bound_m p.chart (neg_ne_zero.mpr h.data.raw.zn) (hs.mono (by decide))
    hi ((p.chart.uniform.bound.pow 4).mul hf)
  rw [map_mul,subst_C] at hh
  exact h.axial_m p (unscale (pow_ne_zero 2 h.data.en) hh)

theorem Reduced.axial_n (h : Reduced P Q S I M D N F z v d e) (p : Axial P Q T z) :
    Bound axisFour (subst (x K) T N) (-4) := by
  obtain ⟨_,hi,hm⟩ := h.near_bounds p
  have hh := congrArg (subst (x K) T) h.right
  rw [residual,map_sub,map_mul,subst_y,map_mul,map_pow,subst_x] at hh
  have he := (hi.mono (by decide : (-7:ℤ) ≤ -6)).sub ((p.chart.bound T).mul hm)
  rw [hh] at he
  exact strip_x he (by decide)

end J2.ThreeEightyFour.Atlas
