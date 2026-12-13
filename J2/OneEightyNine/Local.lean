module

public import J2.Eightfold.Pole
public import J2.Residue.AtColumn
public import J2.Residue.Infinity
public import J2.Cover.Orbit

/-! # A third order pole with zero simple pole coefficient -/

@[expose] public section
noncomputable section
namespace J2.OneEightyNine
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R H : Plane K} {A r d : Polynomial K} {z : K}

structure AtEight (r d : Polynomial K) : Prop where
  data : ∃ W, Expansion r d W 6 30 ∧ X^3 ∣ W ∧ W.coeff 3 ≠ 0 ∧ W.coeff 5 = 0

theorem AtEight.bound (h : AtEight r d) (hd : d ≠ 0) :
    r ≠ 0 ∧ d.rootMultiplicity 0 ≤ r.rootMultiplicity 0 + 3 := by
  obtain ⟨W,hW,hw,hn,_⟩ := h.data
  obtain ⟨hr,ht⟩ := hW.order hd (by decide) hw hn
  exact ⟨hr,by omega⟩

theorem at_eight [CharZero K] [IsAlgClosed K] {g : ℕ}
    (h : Branch P Q H z g 2 3 24 9 3 1 3 2 8)
    (hp : Top (axis 1) P 18) (hr : Fraction P Q 18 A R) :
    AtEight (slice R 17) (A*slice P 18) := by
  obtain ⟨U,V,T,W,f,J,hm,hd,hk,hf,hg,hn,hj,hw,ht,ha⟩ :=
    h.expansion hp (by decide) (by decide : 3*3+3 = 2*3+6) (by decide : 0 < 30) hr
  have hc : Eightfold.Column U V f J := by
    refine ⟨hm,by omega,hk,?_,hf,hg,hn,hj⟩
    intro t htt
    have := Cover.two_orders hm.ne_zero htt
    omega
  refine ⟨_,ha,X_pow_dvd_iff.mpr fun i hi => ?_,?_,?_⟩
  · rw [slice_coeff]
    exact hc.below_three hw (by decide) hi
  · rw [slice_coeff]
    exact hc.residue_of_piece hw ht (by rw [hd])
  · rw [slice_coeff]
    exact hw.resonance (by decide) hj hn (by decide) (by decide)

theorem AtEight.impossible [CharZero K] (h : AtEight r d) (hd : d ≠ 0)
    (t k : K) (ht : t ≠ 0) (hs : r*(X^3*(X-C t)^3) = C k*d) : False := by
  obtain ⟨W,hW,hw,hn,he⟩ := h.data
  obtain ⟨c,hc,hv⟩ := hW.clear hd hs
  have hh : X^30 ∣ C k*X^6-X^3*(C c*((X-C t)*((X-C t)*((X-C t)*W)))) := by
    convert hv using 1
    ring
  have h₁ := X_pow_dvd_iff.mp hh 7 (by decide)
  have h₂ := X_pow_dvd_iff.mp hh 8 (by decide)
  have hz := X_pow_dvd_iff.mp hw 2 (by decide)
  have hz' := X_pow_dvd_iff.mp hw 1 (by decide)
  simp only [coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul',sub_mul,coeff_X_mul] at h₁ h₂
  norm_num [coeff_sub,coeff_X_mul,coeff_C_mul,hz,hz',he,hc] at h₁ h₂
  apply mul_ne_zero (mul_ne_zero (by norm_num : (6:K) ≠ 0) (pow_ne_zero 2 ht)) hn
  linear_combination 3*h₁ + t*h₂

end J2.OneEightyNine
