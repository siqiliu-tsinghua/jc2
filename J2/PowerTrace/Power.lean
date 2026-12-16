module

public import J2.Residue.Horizontal
public import J2.Residue.PowerDirection
public import J2.Residue.Compare

/-! # Rational primitives and pole estimates for all ordinary powers -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {m p i j E F : ℕ} {a b d r c : ℤ}
    {A : Polynomial K} {z : K}

open MvPolynomial in
/-- The residue of Q^p / P has the trace of Q^(p+1) as a primitive, up to a scalar. -/
theorem Fraction.exact_power [CharZero K] (h : Fraction P (Q^p) m A R)
    (hp : Top (axis 1) P m) (hm : 0 < m) (ht : slice P m ≠ 0) (hj : Keller P Q) :
    ExactDerivative (slice R (m-1)) (A*slice P m) := by
  obtain ⟨J,hJ,hⱼ⟩ := hj
  have hc : -jac P (Q^(p+1)) = C (-(↑(p+1:ℕ)*J))*Q^p := by
    rw [jac_pow_right,hⱼ,map_neg,map_mul,map_natCast,Nat.add_sub_cancel]
    ring
  obtain ⟨_,hx⟩ := bound_exists (Q^(p+1)*pderiv 1 P) (axis 1)
  obtain ⟨_,hy⟩ := bound_exists (Q^(p+1)*pderiv 0 P) (axis 1)
  obtain ⟨i,S,hs⟩ := fraction hp.bound hm hx
  obtain ⟨j,T,hT⟩ := fraction hp.bound hm hy
  have he := h.trace_eq hp hm hc hs hT (pow_ne_zero j ht)
  let c := -(↑(p+1:ℕ)*J)
  have hn : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hJ)
  refine ⟨Polynomial.C c⁻¹*slice S (m-1),slice P m^i*slice P m,
    mul_ne_zero (pow_ne_zero i ht) ht,?_⟩
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hn)
  have hv : Polynomial.C c*Polynomial.C c⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
  change Polynomial.C c*_ * _ * _ = _ at he
  linear_combination -(slice P m)*he + (A*slice P m*
    (Polynomial.derivative (slice S (m-1))*(slice P m^i*slice P m) -
      slice S (m-1)*Polynomial.derivative (slice P m^i*slice P m)))*hv

theorem Fraction.estimate_power [CharZero K] [IsAlgClosed K] (h : Fraction P (Q^p) m A R) (hpow : 0 < p)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (hw : Bound (dir a b) P r)
    (ha : a ≠ 0) (he : (j:ℤ)*a+m*b = r) (hn : (slice P m).coeff j ≠ 0)
    (hA : Bound (dir a b) (along A) d)
    (hr : (slice R (m-1)).coeff i ≠ 0) (hj : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (hE : 0 ≤ r-a*E) (hg : (b-a*c)*m ≤ r-a*E) :
    r-a*E ≤ (r-a*E+d+a*↑(F*p:ℕ)-i*a-((m:ℤ)-1)*b)*m := by
  obtain ⟨_,_,hk,hle,_,hZ⟩ := h.power_direction hpow hp hm hw ha he hn hA hr hj hc hE hg
  exact hZ.trans (mul_le_mul_of_nonneg_left (by omega)
    (nonneg_of_mul_nonneg_left (hE.trans hZ) (by omega)))

open Polynomial in
theorem Fraction.infinity_power {k b : ℕ} [CharZero K] [IsAlgClosed K] (h : Fraction P (Q^p) m A R) (hpow : 0 < p)
    (hp : Bound (axis 1) P m) (hm : 0 < m) (ha : A ≠ 0) (ht : slice P m ≠ 0)
    (hr : slice R (m-1) ≠ 0) (hj : Keller P Q)
    (hb : Bound (dir 1 b) P ((slice P m).natDegree+(m:ℤ)*b))
    (hk : 0 < k) (hd : k*m ≤ (slice P m).natDegree) :
    (slice R (m-1)).natDegree + k ≤ (A*slice P m).natDegree := by
  have hl := (Nat.le_mul_of_pos_left m hk).trans hd
  have ht' := h.estimate_power hpow hp hm hb (by decide) (j := (slice P m).natDegree) (by ring)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ht)
    (along_degree le_rfl b) (i := (slice R (m-1)).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hr)
    (jac_source hj) (by decide) (by simp; positivity)
    (by simp; rw [add_mul,one_mul,mul_comm (b:ℤ)]; omega)
  norm_num at ht'
  rw [natDegree_mul ha ht]
  by_contra! hn
  have hv : ((slice P m).natDegree:ℤ)+A.natDegree-(slice R (m-1)).natDegree < k := by omega
  have h₁ := mul_lt_mul_of_pos_right hv (Int.natCast_pos.mpr hm)
  have h₂ : (k:ℤ)*m ≤ (slice P m).natDegree := by exact_mod_cast hd
  have : (0:ℤ) < 0 := by linear_combination ht' + h₁ + h₂
  omega

open Polynomial in
theorem Fraction.finite_power [CharZero K] [IsAlgClosed K] (h : Fraction P (Q^p) m A R) (hpow : 0 < p)
    (hp : Bound (axis 1) P m) (hj : Keller P Q)
    (ha : slice P m ≠ 0) (hr : slice R (m-1) ≠ 0) (hz : (slice P m).rootMultiplicity z < m) :
    A.rootMultiplicity z+(slice P m).rootMultiplicity z ≤ (slice R (m-1)).rootMultiplicity z := by
  let l := (slice P m).rootMultiplicity z
  have h' := h.translate z
  rw [map_pow] at h'
  have hJ := jac_source ((translateX_keller z).comp hj)
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hm : (l:ℤ) < m := by unfold l; omega
  have hle : (m:ℤ) ≤ m*m := by
    exact le_mul_of_one_le_right (by omega) (by omega)
  have ht := h'.estimate_power hpow (hp.translateX_y z) (by omega) (hp.finite hz) (by decide)
    (j := l) (by dsimp only [l]; ring) (coeff _ _ ha) (along_finite A z m) (coeff _ _ hr)
    hJ (by decide) (by simp; omega) (by norm_num; rw [sub_mul,one_mul]; omega)
  by_contra! hn
  have hh : ((slice R (m-1)).rootMultiplicity z:ℤ) ≤ A.rootMultiplicity z + (l:ℤ) - 1 := by
    unfold l; omega
  norm_num at ht
  unfold l at *
  have hbad : (0:ℤ) < 0 := by linear_combination ht + mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg m) + hm
  exact lt_irrefl _ hbad

end J2.Residue
