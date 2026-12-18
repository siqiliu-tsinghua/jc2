module

public import J2.Orbit363.Rim

/-! # The cubic approximation modulo the eighth power -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



theorem grid_vertical (f : K[X]) : Grid (vertical f) 0 4 0 := by
  intro d hd
  have hh : entry (vertical f) (d 0) (d 1) ≠ 0 := by
    rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hd
  rw [← slice_coeff,slice_vertical,coeff_C] at hh
  split at hh
  · rename_i he
    simp [he]
  · contradiction

theorem grid_corr (f g : K[X]) : Grid (vertical f+x K^4*vertical g) 0 4 0 := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd|hd
  · exact grid_vertical _ _ hd
  have hh := (((grid_x K 0 4).pow 4).mul (grid_vertical g)) _ hd
  norm_num at hh ⊢
  omega

theorem grid_lift (hp : Grid P 0 4 0) (hs : Grid S 0 4 0)
    (hd : x K^q ∣ P-S^22) (hl : (q = 1 ∧ m = 4) ∨ (q = 5 ∧ m = 8)) :
    x K^m ∣ P-S^22 := by
  apply x_pow_dvd
  intro d hh
  have hq := x_order_le hd hh
  have h : Grid (S^22) 0 4 0 := by simpa using hs.pow 22
  have he := (Finset.mem_union.mp (MvPolynomial.support_sub _ P (S^22) hh)).elim (hp _) (h _)
  norm_num at he
  omega

theorem linear (hd : f.natDegree ≤ 1) : ∃ α β : K, f = C α*X+C β := by
  refine ⟨f.coeff 1,f.coeff 0,?_⟩
  simpa [Finset.sum_range_succ,add_comm] using f.as_sum_range_C_mul_X_pow' (n := 2) (by omega)

variable [CharZero K] [IsAlgClosed K]

theorem approximate (h : Sheet P Q R f J) (g : Roots (Sheet.back P) b) :
    ∃ α β : K, x K^8 ∣ Sheet.back P-mirror b α β^22 := by
  let F := rim b
  have ht : border (Sheet.back P) = F^22 :=
    g.rim (h.table.monic.invert h.table.first)
  have hd : x K ∣ Sheet.back P-vertical F^22 :=
    x_dvd (by rw [map_sub,map_pow,border_vertical,ht,sub_self])
  obtain ⟨U,hU⟩ := grid_lift h.grid (grid_vertical F) (by simpa only [pow_one] using hd :
    x K^1 ∣ Sheet.back P-vertical F^22) (m := 4) (by decide)
  obtain ⟨W,hW,dW⟩ : ∃ W : K[X], border U = F^21*W ∧ W.natDegree ≤ 1 := by
    by_cases hn : border U = 0
    · exact ⟨0,by simp [hn],by simp⟩
    obtain ⟨W,hW⟩ := rim_error h g ⟨by decide,hn,_,_,hU,rfl⟩
    have hw : W ≠ 0 := fun he => hn (by rw [hW,he,mul_zero])
    have he : Level (dir 1 3) (vertical F) 3 :=
      by simpa [F,rim_deg] using Approx.vertical_level (by decide : (0:ℤ) ≤ 3) F
    have hb : Bound (dir 1 3) (Sheet.back P-vertical F^22) 198 :=
      (show Bound (dir 1 3) (Sheet.back P) 198 from reverse_level h).sub (he.pow 22)
    rw [hU] at hb
    have hj := hb _ (MvPolynomial.mem_support_iff.mpr ((entry_row U 4 (border U).natDegree).trans_ne
      (coeff_natDegree.trans_ne (leadingCoeff_ne_zero.mpr hn))))
    rw [wt_dir,idx_left,idx_right,hW,natDegree_mul (pow_ne_zero _ (rim_ne _)) hw,
      natDegree_pow,rim_deg] at hj
    exact ⟨W,hW,by omega⟩
  let G := C (22:K)⁻¹*W
  obtain ⟨α,β,hG⟩ := linear (show G.natDegree ≤ 1 from (natDegree_C_mul_le _ _).trans dW)
  have hm : mirror b α β = vertical F+x K^4*vertical G := by
    rw [hG]
    simp [F,rim,mirror]
  refine ⟨α,β,?_⟩
  rw [hm]
  apply grid_lift h.grid (grid_corr _ _) (q := 5) _ (by decide)
  obtain ⟨Z,hZ,hz⟩ := Approx.correction (vertical F) (vertical G) (by decide : 0 < 4) 22
  have hn : (22:K[X])*C (22:K)⁻¹ = 1 := by
    rw [← show C (22:K) = 22 by rw [map_ofNat],← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have hh : border (U-Z) = 0 := by
    rw [map_sub,hz,border_vertical,border_vertical,hW]
    unfold G
    rw [show ↑(22:ℕ) = (22:K[X]) by norm_num,show 22-1 = 21 by rfl]
    linear_combination -F^21*W*hn
  rw [hZ,← sub_sub,hU,← mul_sub,show 5 = 4+1 by rfl,pow_succ]
  exact mul_dvd_mul_left _ (x_dvd hh)

end J2.Orbit363
