module

public import J2.Eighteen.Rows
public import J2.TwoForty.Fifteen.Degree

/-! # A common discriminant bound for the two narrow tables -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {J u L a c : K} {r m n : ℕ}

theorem Slab.bound {p e i : ℕ} {P : Plane K} (h : Slab r p e P) :
    (coeffX P i).natDegree ≤ (6-r*p)*e+i*r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have ht := h.side _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_neg,mul_one,← Nat.cast_mul] at ht
  omega

theorem Slab.degree {p e : ℕ} {P : Plane K} (h : Slab r p e P) :
    (border P).natDegree = (6-r*p)*e := by
  rw [← coeffX_zero]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa only [zero_mul,add_zero] using h.bound (i := 0)
  rw [coeffX_coeff]
  exact h.low

open TwoRoots in
theorem Rows.spectrum [CharZero K] {P Q : Plane K} (h : Rows r P Q J u L a c) :
    TwoForty.Fifteen.Spectrum (border P) (coeffX P 1) (coeffX P 2) (border Q)
      (coeffX Q 1) (coeffX Q 2) (coeffX Q 3) J u L a c := by
  have he := h.source
  have ht := congrArg border he
  rw [border_localJac,target_eq] at ht
  norm_num at ht
  have h₁ := congrArg (fun P => coeffX P 1) he
  have h₂ := congrArg (fun P => coeffX P 2) he
  have h₃ := congrArg (fun P => coeffX P 3) he
  have h₄ := congrArg (fun P => coeffX P 4) he
  have hs : ∀ i : ℕ, 3 < i → coeffX Q i = 0 := fun _ hi => h.big.box.left.coeffX_zero (by omega)
  have hp : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => h.small.box.left.coeffX_zero (by omega)
  simp only [target,coeffX_add,coeffX_sub,coeffX_x_vertical] at h₁ h₂ h₃ h₄
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁ h₂ h₃ h₄
  norm_num [hs,hp] at h₁ h₂ h₃ h₄
  have hr : r ≤ 4 := by rcases h.allowed with rfl|rfl <;> decide
  exact ⟨⟨by rw [h.small.degree];omega,by rw [h.small.degree,h.big.degree];omega,h.a₀,h.b₀,h.jn,
    by linear_combination ht⟩,h.c₀,by rw [map_mul];linear_combination h₁,
    by rw [map_mul];linear_combination h₂,by rw [map_mul,map_mul];linear_combination h₃,
    by rw [map_mul];linear_combination h₄⟩

open TwoForty.Fifteen

variable [CharZero K] {P Q : Plane K}

theorem Rows.discriminant (h : Rows r P Q J u L a c) :
    (delta (border P) (coeffX P 1) (coeffX P 2)).natDegree ≤ 12 := by
  have ha := h.small.degree
  have hd := h.big.degree
  have hb := h.small.bound (i := 1)
  apply degree_limit (r := r) h.spectrum.angle (by omega) h.spectrum.product h.spectrum.variance <;>
    rcases h.allowed with rfl|rfl <;> omega

theorem Rows.middle (h : Rows r P Q J u L a c) : (coeffX P 1).natDegree = 12-r := by
  have hd := h.discriminant
  have ha := h.small.degree
  have ht : (coeffX P 2).natDegree = 12 := Discriminant.degree h.small.box.right h.small.high
  have hn : coeffX P 2 ≠ 0 := by intro hz; rw [hz,natDegree_zero] at ht;omega
  have he : 4*border P*coeffX P 2 = delta (border P) (coeffX P 1) (coeffX P 2) + coeffX P 1^2 :=
    (sub_add_cancel _ _).symm
  have hb := h.small.bound (i := 1)
  have hh := natDegree_add_le (delta (border P) (coeffX P 1) (coeffX P 2)) (coeffX P 1^2)
  have hm := h.spectrum.angle.na
  rw [← he,natDegree_mul (mul_ne_zero (by norm_num) hm) hn,natDegree_mul
    (show (4:Polynomial K) ≠ 0 by norm_num) hm,natDegree_pow] at hh
  rcases h.allowed with rfl|rfl <;> norm_num at * <;> omega

theorem Rows.model (h : Rows 0 P Q J u L a c) :
    ∃ (A D : Polynomial K) (j b d v : K), Model 12 18 A D j b d v := by
  have hs := h.spectrum
  have ha : (border P).natDegree = 12 := h.small.degree
  have hd : (border Q).natDegree = 18 := h.big.degree
  obtain ⟨j,b,d,v,hv⟩ := hs.angle.necessary (h.middle.trans ha.symm)
    ((Discriminant.degree h.small.box.right h.small.high).trans ha.symm).le
    (by rw [ha];exact h.discriminant) hs.value hs.one hs.two
  exact ⟨_,_,_,_,_,_,hs.angle.model ha hd hv⟩

end J2.Eighteen
