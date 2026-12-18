module

public import J2.Fourteen360.Arc
public import J2.Fourteen360.Shift

/-! # A weight bound in the opposite chart -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def widened (A : Plane K) := reindex (dir 1 4) 45 1 A

private theorem regular {β a b : K} (h : Inverted 3 P δ A) (hβ : β ≠ 0) (hl : Light 24 P β a b c) :
    ∃ p : Polynomial K, x K^24 ∣ subst (x K) (x K^4*y K+along p) A := by
  obtain ⟨p,hp,ht⟩ := arc hβ δ a b c
  let t := subst (x K) (x K^4*y K+along p)
  have hz : border (t (quad δ)) ≠ 0 := by simp [t,quad,border_along,hp]
  refine ⟨p,?_⟩
  change x K^24 ∣ t A
  apply x_pow_cancel (P := t (quad δ)^(5*(8*3)))
    (by rw [map_pow]; exact pow_ne_zero _ hz)
  rw [← map_pow,← map_mul,homogeneous h.pull h.box.degree β a b c,map_sum]
  apply Finset.dvd_sum
  intro m hm
  have hi := hl m hm
  rw [wt_inward] at hi
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,show t (x K) = x K from subst_x _ _]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_left
  apply (pow_dvd_pow (x K) (show 24 ≤ m 0+4*m 1 by omega)).trans
  rw [pow_add,pow_mul]
  exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd ht _)

theorem Inverted.wide (h : Inverted 3 P δ A) : Bound (dir 1 4) A 45 := by
  intro m hm
  have h₁ := h.degree _ hm
  have h₂ := h.height _ hm
  rw [wt_dir] at h₁ h₂ ⊢
  omega

theorem Inverted.regular {β a b : K} (h : Inverted 3 P δ A) (hβ : β ≠ 0) (hl : Light 24 P β a b c) :
    ∃ u : Polynomial K, Bound (dir 1 0) (translateY u (widened A)) 21 := by
  obtain ⟨p,hp⟩ := Fourteen360.regular h hβ hl
  obtain ⟨q,hq,he⟩ := truncate_shift (by decide : 0 < 4) hp
  obtain ⟨u,_,hu⟩ := Bound.swap (d := 4) h.wide hq he
  rw [axis0] at hu
  exact ⟨u,hu⟩

theorem Inverted.wide_slice (h : Inverted 3 P δ A) {j t : ℕ} (he : t+3*j = 18) :
    slice (widened A) j = Polynomial.X^t*slice (output 3 A) j := by
  ext i
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hh : 3*j+i+j ≤ 45
  · rw [slice_coeff,widened,h.wide.reindex_entry (i := 45-(4*j+i)) (by omega)]
    split_ifs with hi
    · rw [slice_coeff,output,h.degree.reindex_entry (i := 45-(4*j+i)) (by omega)]
    by_contra hn
    have ht := h.degree _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at ht
    omega
  have hi : t ≤ i := by omega
  rw [ite_eq_left hi]
  have h₁ : (slice (widened A) j).coeff i = 0 := by
    rw [slice_coeff]
    by_contra hn
    have ht := h.wide.invert_level _ (mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at ht
    omega
  rw [h₁,slice_coeff]
  symm
  by_contra hn
  have ht := h.total _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at ht
  omega

end J2.Fourteen360
