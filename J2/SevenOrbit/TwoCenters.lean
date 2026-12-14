module

public import J2.SevenOrbit.Cusp
public import J2.Coefficients.Cone

/-! # Moving two distinct centers limits the degree of each initial polynomial -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K}
  {J z α β : K} {A : ℤ} {k : ℕ}
variable {N D : ℕ} {w : K}

theorem root_bound (hn : border P ≠ 0)
    (hc : Bound (inward 1 1) (center w (x K^k*P)) (-(N:ℤ))) :
    N ≤ k + (border P).rootMultiplicity w := by
  rw [map_mul,map_pow,show center w (x K) = x K from subst_x _ _] at hc
  have hp := hc.unpad_dir _ (row_center_starts hn (z := w) rfl).mem
  rw [wt_dir,idx_left,idx_right] at hp
  omega

theorem order_two (hz : z ≠ w) (hd : Bound (dir 1 1) R D)
    (hl : Bound (inward 1 1) (center z R) (-(N:ℤ)))
    (hr : Bound (inward 1 1) (center w R) (-(N:ℤ))) :
    x K^(2*N-D) ∣ R := by
  by_cases hn : R = 0
  · rw [hn]; exact dvd_zero _
  obtain ⟨q,T,rfl,ht⟩ := first_nonzero_row hn
  have h₁ := root_bound ht hl
  have h₂ := root_bound ht hr
  have h₃ := Cover.two_orders ht hz
  have hm : q + (border T).natDegree ≤ D := by
    have hs := leadingCoeff_ne_zero.mpr ht
    rw [leadingCoeff,border_coeff] at hs
    have hw := hd.unpad_dir _ (MvPolynomial.mem_support_iff.mpr hs)
    rw [wt_dir,idx_left,idx_right] at hw
    omega
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : 2*N-D ≤ q)) _

theorem degree_two (hz : z ≠ w) (hd : Bound (dir 1 1) R D)
    (hl : Bound (inward 1 1) (center z R) (-(N:ℤ)))
    (hr : Bound (inward 1 1) (center w R) (-(N:ℤ))) :
    (border (move z 1 1 N R)).natDegree ≤ D-N := by
  have hi := order_two hz hd hl hr
  have hs : x K^(2*N-D) ∣ center z R := by
    simpa only [map_pow,center,subst_x] using map_dvd (center z) hi
  rw [move,show inward (1:ℕ) (1:ℕ) = inward 1 1 from rfl,hl.border_reindex]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  obtain ⟨d,hm,he⟩ := profile_hit hn
  obtain ⟨hm,hw⟩ := mem_face_iff.mp hm
  have := x_order_le hs hm
  rw [wt_inward] at hw
  omega

end J2.SevenOrbit
