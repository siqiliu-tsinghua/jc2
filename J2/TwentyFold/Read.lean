module

public import J2.TwentyFold.Stage
public import J2.TwoRoots.Bracket
public import J2.Coefficients.Scale

/-! # Reading the first two coefficients after the last reflection -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V W : Plane K} {A B H R T : Polynomial K}
    {a b c d e j u v z w : K} {i k l m n r : ℕ}

open MvPolynomial (pderiv)

theorem flip {j' : ℕ} (h : Bound (dir 1 0) P (r:ℤ)) (hi : i+j' = r) :
    coeffX (reindex (dir 1 0) (r:ℤ) 1 P) j' = coeffX P i := by
  ext s
  rw [coeffX_coeff,coeffX_coeff,h.reindex_entry (i := i) (by omega)]

theorem width (P : Plane K) (r : ℕ) :
    Bound (axis 0) (reindex (dir 1 0) (r:ℤ) 1 P) r := by
  intro m hm
  obtain ⟨d,_,rfl⟩ := reindex_hit hm
  rw [wt_axis,idx_left,wt_dir]
  omega

theorem border_shift (h : R.eval 0 = 0) (P : Plane K) :
    border (translate R P) = border P := by
  rw [translate,border_subst,map_add,border_along,h,map_zero,add_zero,border_y,comp_X]

theorem shift_one (h : R.eval 0 = 0) (P : Plane K) :
    coeffX (translate R P) 1 =
      coeffX P 1+derivative (border P)*Polynomial.C ((derivative R).eval 0) := by
  rw [← border_dx,translate,pderiv_subst,map_add (pderiv 0),along_dx]
  rw [show pderiv 0 (x K) = 1 by simp [x],show pderiv 0 (y K) = 0 by simp [y],
    mul_one,zero_add,map_add,map_mul,← translate,← translate,border_shift h,border_shift h,
    border_dx,border_dy,border_along]

structure Read (r : ℕ) (P : Plane K) (v : K) : Prop where
  bound : Bound (axis 0) P r
  full : (coeffX P r).natDegree = 7*r
  low : ∀ i < r, (coeffX P i).natDegree < 7*r
  zero : Polynomial.X ∣ coeffX P r
  first : Polynomial.X ∣ coeffX P (r-1)-Polynomial.C v*derivative (coeffX P r)

theorem Band.read (h : Band r P) (hr : 2 ≤ r)
    (hc : Bound (dir 1 0) (translate (offset c u a) (stage r P)) r) :
    Read r (output r (offset c u a) P) (-(a*u)) := by
  have ho : (offset c u a).eval 0 = 0 := by simp [offset]
  have hd : (derivative (offset c u a)).eval 0 = -(a*u) := by
    simp [offset,derivative_pow]
  have ht := flip hc (i := 0) (j' := r) (by omega)
  rw [coeffX_zero,border_shift ho] at ht
  obtain ⟨hb,v,hv,hs⟩ := h.translated (offset c u a)
  have higher (i j : ℕ) (hj : 7*r < j) :
      (coeffX (translate (offset c u a) (stage r P)) i).coeff j = 0 := by
    rw [coeffX_coeff,← slice_coeff,hb.slice_zero (by omega),coeff_zero]
  refine ⟨width _ _,?_,?_,?_,?_⟩
  · rw [output,flip hc (i := 0) (by omega)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (higher 0)
    rw [coeffX_coeff,← slice_coeff,hs,coeff_C_zero]
    exact hv
  · intro i hi
    rw [output,flip hc (i := r-i) (by omega)]
    apply GD.degree_drop (natDegree_le_iff_coeff_eq_zero.mpr (higher _)) _ (by omega)
    rw [coeffX_coeff,← slice_coeff,hs,coeff_C,ite_eq_right (by omega)]
  · rw [output,ht,X_dvd_iff, border_coeff]
    exact h.origin 0 (by omega)
  rw [output,ht,flip hc (i := 1) (by omega),shift_one ho,hd,mul_comm (Polynomial.C _),
    add_sub_cancel_right,X_dvd_iff,coeffX_coeff]
  exact h.origin 1 hr

end J2.TwentyFold
