module

public import J2.ThreeEightyFour.AtlasReduced

/-! # Orders of the quartic at the original axis and the double point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}


variable {ω : Weight}

theorem Spot.vanish (p : Spot ω H T c) (hv : (border F).eval c = 0) :
    Bound ω (subst H T F) (-1) := by
  have hz : (border (subst H T F)).eval 0 = 0 := by
    rw [border_at p.origin,Polynomial.eval_comp,p.value,hv]
  rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff] at hz
  intro m hm
  by_contra! ht
  rw [wt_pair] at ht
  have hu (i : Fin 2) (hi : ω i < 0) : (m i:ℤ)*ω i ≤ -(m i:ℤ) := by
    nlinarith
  have h₀ := hu 0 p.neg
  have h₁ := hu 1 p.down
  have he : m = idx 0 0 := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  exact mem_support_iff.mp hm (by rw [he,hz])

theorem Reduced.bound_m (h : Reduced P Q S I M D N F z v d e) (p : Spot ω H T c) (hc : c ≠ 0)
    (hs : Bound ω (subst H T S) A) (hi : Bound ω (subst H T I) A)
    (hf : Bound ω (H^4*subst H T F) A) :
    Bound ω (subst H T (C (e^2)*M)) A := by
  have ht := p.unit (p.value.trans_ne hc)
  have hu : Bound ω (2*(T*subst H T I)) A :=
    ((p.bound _).mul (ht.bound.mul hi)).mono (by omega)
  have hq := hf.sub (hs.sub hu)
  have he := congrArg (subst H T) h.four
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat,subst_x,subst_y] at he
  rw [he,add_sub_cancel_left] at hq
  rw [map_mul,subst_C]
  exact (strip_factor (ht.pow 2) hq (by omega : A ≤ _+A)).C_mul _

theorem Reduced.bound_f (h : Reduced P Q S I M D N F z v d e) (p : Spot ω H T c)
    (hs : Bound ω (subst H T S) A) (hi : Bound ω (subst H T I) A)
    (hm : Bound ω (subst H T M) A) :
    Bound ω (subst H T F) (A-4*ω 0) := by
  have ht := p.bound T
  have hu : Bound ω (2*(T*subst H T I)) A :=
    ((p.bound _).mul (ht.mul hi)).mono (by omega)
  have hq := (hs.sub hu).add (((ht.pow 2).mul hm).mono (by omega))
  have he := congrArg (subst H T) h.four
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat,subst_x,subst_y] at he
  rw [← he] at hq
  exact strip_factor (p.uniform.pow 4) hq (by omega)

variable [CharZero K]

theorem Reduced.far_nonzero (h : Reduced P Q S I M D N F z v d e) : (border F).eval (v-z) ≠ 0 := by
  obtain ⟨H,T,p⟩ := h.far
  intro hz
  have hu := h.data.raw.double_u p
  rw [map_mul,subst_C] at hu
  apply h.data.raw.nonvanishing p
  exact h.bound_m p.chart (sub_ne_zero.mpr h.data.raw.diff.symm)
    ((h.data.raw.double_s p).mono (by decide)) ((unscale h.data.en hu).mono (by decide))
    ((p.chart.uniform.bound.pow 4).mul (p.chart.vanish hz))

theorem Reduced.near_bounds (h : Reduced P Q S I M D N F z v d e) (p : Axial P Q T z) :
    Bound axisFour (subst (x K) T S) (-8) ∧ Bound axisFour (subst (x K) T I) (-7) ∧
    Bound axisFour (subst (x K) T M) (-6) := by
  have hu := h.data.raw.axial_u p
  rw [map_mul,subst_C] at hu
  have hv : Bound axisFour (subst (x K) T (C (e^2)*M)) (-4) :=
    h.bound_m p.chart (neg_ne_zero.mpr h.data.raw.zn)
      ((h.data.raw.axial_s p).mono (by decide)) ((unscale h.data.en hu).mono (by decide))
      ((p.chart.uniform.bound.pow 4).mul (p.chart.bound _))
  have hs := h.data.raw.axial_s_two p hv
  have ht := h.data.raw.cut.map (subst (x K) T)
  rw [subst_x] at ht
  have h₁ := ht.bound_u p.chart.uniform p.first hs (by decide)
  have h₂ := ht.bound_v p.chart.uniform p.first p.second hs (by decide) (by decide)
  rw [map_mul,subst_C] at h₁ h₂
  exact ⟨hs,unscale h.data.en h₁,unscale (pow_ne_zero 2 h.data.en) h₂⟩

theorem Reduced.axial_f (h : Reduced P Q S I M D N F z v d e) (p : Axial P Q T z) : Bound axisFour (subst (x K) T F) (-2) := by
  obtain ⟨hs,hi,hm⟩ := h.near_bounds p
  exact h.bound_f p.chart (hs.mono (by decide : (-8:ℤ) ≤ -6)) (hi.mono (by decide)) hm

end J2.ThreeEightyFour.Atlas
