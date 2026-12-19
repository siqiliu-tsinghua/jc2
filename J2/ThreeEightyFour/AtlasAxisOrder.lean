module

public import J2.ThreeEightyFour.AtlasDifference
import J2.Univariate.Change

/-! # The first quotient has a double zero on the axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}


theorem axial_flat (hc : Cut (x K) P Q S U V D) (hp : Bound axisFour P (-16))
    (hs : Bound axisFour S (-7)) (hu : Bound axisFour U (-5)) [CharZero K] :
    (band axisFour (-5) U).natDegree = 0 := by
  have he := band_lower hp (by decide : (-16:ℤ) < -14)
  rw [hc.first,map_add,band_power hs 2 (by decide),← map_ofNat (C : K →+* Plane K) 2,
    band_C,band_shift hu 9 (by decide)] at he
  have hd := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left he)
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_neg,
    Polynomial.natDegree_C_mul (by norm_num : (2:K) ≠ 0)] at hd
  have hh : (band axisFour (-5) U).natDegree ≤ 1 := by
    apply band_le
    intro m _ hm
    rw [wt_inward] at hm
    omega
  omega

theorem axial_pair (hp : Bound axisFour P (-7))
    (hu : Bound axisFour U (-5)) (hT : Bound axisFour T 0)
    (hf : (band axisFour (-5) U).natDegree = 0)
    (he : P-T*U = x K*R) :
    Bound axisFour R (-4) ∧ (border R).coeff 1 = 0 := by
  have hh := (hp.mono (by decide : (-7:ℤ) ≤ -5)).sub (hT.mul hu)
  rw [he,← pow_one (x K)] at hh
  have hr : Bound axisFour R (-4) := strip_x hh (by decide)
  refine ⟨hr,?_⟩
  have ht : (band axisFour 0 T).natDegree ≤ 0 := by
    apply band_le
    intro m _ hm
    rw [wt_inward] at hm
    omega
  have hm := congrArg (band axisFour (-5)) he
  rw [map_sub,band_lower hp (by decide),band_prod hT hu (by decide),zero_sub,
    ← pow_one (x K),band_shift hr 1 (by decide)] at hm
  rw [border_coeff,← band_coeff (ω := axisFour) (A := -4) _ (by decide)
    (by simp [wt_inward,axisFour]),← hm]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_neg]
  exact Polynomial.natDegree_mul_le.trans_lt (by omega)

theorem axis_order (hh : Spot axisFour (x K) T c) (hr : border R ≠ 0)
    (hp : Bound axisFour (subst (x K) T R) (-4))
    (he : (border (subst (x K) T R)).coeff 1 = 0) : 2 ≤ (border R).rootMultiplicity c := by
  have hu := hh.order hr hp
  have hn : border (subst (x K) T R) ≠ 0 := by
    rw [border_at hh.origin]
    intro hz
    have hi := ((Polynomial.comp_eq_zero_iff.mp hz).resolve_left hr).2
    exact hh.slope (by rw [hi,Polynomial.derivative_C,Polynomial.eval_zero])
  have hv := order_comp hr hh.slope
  rw [← border_at hh.origin,hh.value,row_order_zero] at hv
  have hx := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn
  rw [hv] at hx
  by_contra! hl
  have : (border R).rootMultiplicity c = 1 := by rw [axisFour,inward_one] at hu; omega
  exact hx (by rw [this,he])

variable [CharZero K]

theorem ChainData.left_order (h : ChainData P Q S I M D z v d e) (p : Axial P Q T z)
    (he : residual S I = x K*R) (hr : border R ≠ 0) :
    2 ≤ (border R).rootMultiplicity (-z) := by
  have ht := h.raw.cut.map (subst (x K) T)
  rw [subst_x] at ht
  have hs := h.raw.axial_s p
  have hu := h.raw.axial_u p
  have hf := axial_flat ht p.first hs hu
  rw [map_mul,subst_C] at hu hf
  rw [band_C,Polynomial.natDegree_C_mul h.en] at hf
  have hh := congrArg (subst (x K) T) he
  rw [residual,map_sub,map_mul,subst_y,map_mul,subst_x] at hh
  obtain ⟨hp,hm⟩ := axial_pair hs (unscale h.en hu) (p.chart.bound _) hf hh
  exact axis_order p.chart hr hp hm

theorem ChainData.light_order (h : ChainData P Q S I M D z v d e) (p : DoubleSite P Q H T z v)
    (he : residual S I = x K*R) (hr : border R ≠ 0) :
    2 ≤ (border R).rootMultiplicity (v-z) := by
  have hu := h.raw.double_u p
  rw [map_mul,subst_C] at hu
  have hh := ((h.raw.double_s p).mono (by decide : (-21:ℤ) ≤ -15)).sub
    ((p.chart.bound T).mul (unscale h.en hu))
  rw [← show subst H T (y K*I) = T*subst H T I by rw [map_mul,subst_y],
    ← map_sub,← residual,he,map_mul,subst_x] at hh
  have hl := p.chart.order hr (strip_factor p.chart.uniform hh (by decide : _ ≤ _+ -12))
  rw [light,inward_one] at hl
  omega

end J2.ThreeEightyFour.Atlas
