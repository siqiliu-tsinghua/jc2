module

public import J2.Residue.MonicTangent
public import J2.Residue.ReadZoom
public import J2.Coefficients.Horizontal

/-! # The first residue of a fraction after a quadratic change of parameter -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {n N : ℕ} {G : K[X]} {a v : K}

theorem coeffX_first_mul (P Q : Plane K) :
    coeffX (P*Q) 1 = border P*coeffX Q 1+coeffX P 1*border Q := by
  simp [coeffX_mul,Finset.sum_range_succ]

theorem coeffX_first_pad {Z : Plane K} (h : P = Q+x K^N*Z) (hn : 1 < N) :
    coeffX P 1 = coeffX Q 1 := by
  rw [h,coeffX_add,coeffX_vanish (dvd_mul_right _ _) hn,add_zero]

theorem first_degree (h : Low P n) : (coeffX P 1).degree < ↑n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeffX_coeff,← slice_coeff,low_iff.mp h j hj,coeff_zero]

theorem monic_first (h : MonicY P n) : (coeffX P 1).degree < ↑n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeffX_coeff,← slice_coeff]
  rcases eq_or_lt_of_le hj with rfl|hl
  · rw [h.top,coeff_one,ite_eq_right (by decide)]
  rw [h.bound.slice_zero (by omega),coeff_zero]

/-- After removing a change of coordinates with the indicated first jet,
the first residue equals the ordinary residue of G at the boundary. -/
theorem AtIndex.read_tangent (h : AtIndex P Q (n+2) N 1 v) (hn : 1 < N)
    (hd : (border P).natDegree = n+2)
    (hp : coeffX P 1 = C a*(X*GD.radial (border P)-X*border P))
    (hq : coeffX Q 1 = C a*(X*GD.radial (border Q)+X*border Q)+G) :
    ∃ W : K[X], W.degree < ↑(n+2:ℕ) ∧ W.coeff (n+1) = v*(border P).coeff (n+2) ∧
      border P ∣ G-W := by
  obtain ⟨D,R,w,hr⟩ := h
  obtain ⟨V,H,Z,T,_,h₁,h₂⟩ := w.data
  have h₀ := border_of_pad h₁ (by omega)
  rw [map_mul] at h₀
  have hv : border V ≠ 0 := by
    have hh := ne_zero_of_natDegree_gt (show 0 < (border P).natDegree by omega)
    rw [h₀] at hh
    exact right_ne_zero_of_mul hh
  have ht := hd
  rw [h₀,natDegree_mul w.monic.border_ne hv,w.monic.border_degree] at ht
  let u := (border V).coeff 0
  have hu : border V = C u := eq_C_of_natDegree_eq_zero (by omega)
  rw [hu] at h₀ hv
  have hE : C a*C u*(X*GD.radial (border D)-X*border D) =
      C u*coeffX D 1+border D*coeffX V 1 := by
    have e := coeffX_first_pad h₁ hn
    rw [hp,h₀,coeffX_first_mul,hu,GD.radial,derivative_mul,derivative_C] at e
    unfold GD.radial
    linear_combination e
  have hV := drift_unique w.monic.border_degree w.monic.border_top (monic_first w.monic) hE
  have hG := coeffX_first_pad h₂ hn
  have hQ := border_of_pad h₂ (by omega)
  rw [map_add,map_mul,map_mul,hu] at hQ
  rw [hq,hQ,coeffX_add,coeffX_first_mul,coeffX_first_mul,hV,hu] at hG
  rw [hV] at hE
  have hdiv := adjust_dvd (C_ne_zero.mp hv) hE hG
  have had := adjust_degree w.monic.border_degree w.monic.border_top (low_border w.low)
  refine ⟨C u*(coeffX R 1-C a*adjust (border D) (border R) n),?_,?_,?_⟩
  case refine_3 =>
    rw [h₀]
    have ht := mul_dvd_mul hdiv (show C u ∣ 1 from (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hv))).dvd)
    rwa [mul_one] at ht
  · rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_C_mul,coeff_sub,coeff_C_mul,(degree_lt_iff_coeff_zero _ _).mp
      (first_degree w.low) _ hj,(degree_lt_iff_coeff_zero _ _).mp had _ (by omega)]
    ring
  change entry R 1 (n+1) = v at hr
  rw [coeff_C_mul,coeff_sub,coeff_C_mul,(degree_lt_iff_coeff_zero _ _).mp had _ le_rfl,
    coeffX_coeff,hr,h₀,coeff_mul_C,w.monic.border_top]
  ring

end J2.Residue
