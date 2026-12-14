module

public import J2.TwoTwentyEight.Degrees
public import J2.OneTwentySix.Edge

/-! # The top two coefficients on the short quadratic face -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] {P Q R : Plane K}
    {f M D E : Polynomial K} {J z : K}

theorem eighth_face (hb : Bound (axis 0) P 8) (hp : MonicY P 32) (hz : z ≠ 0)
    (hr : (faceCol (dir 2 1) 32 P).rootMultiplicity z = 8) :
    faceCol (dir 2 1) 32 P = expand K 2 (X^8*(X+C (-(z^2)))^8) := by
  let g := faceCol (dir 2 1) 32 P
  let G := expand K 2 (X^8*(X+C (-(z^2)))^8)
  have hit {j : ℕ} (h : g.coeff j ≠ 0) : 16 ≤ j ∧ j ≤ 32 ∧ 2 ∣ j := by
    obtain ⟨d,hd,rfl⟩ := profile_hit (i := 1) h
    obtain ⟨hd,hw⟩ := mem_face_iff.mp hd
    have hh := hb _ hd
    rw [wt_axis] at hh
    rw [wt_dir] at hw
    omega
  have aux (j : ℕ) : G.coeff j = if 2 ∣ j then
      if 8 ≤ j/2 then (-(z^2))^(8-(j/2-8))*↑((8:ℕ).choose (j/2-8)) else 0 else 0 := by
    rw [show G = expand K 2 (X^8*(X+C (-(z^2)))^8) from rfl,
      coeff_expand (by decide),coeff_X_pow_mul',coeff_X_add_C_pow]
  have even {j : ℕ} (h : (g-G).coeff j ≠ 0) : 2 ∣ j := by
    by_contra hn
    rw [coeff_sub,aux,ite_eq_right hn,sub_zero] at h
    exact hn (hit h).2.2
  have gap : Gaps 2 (g-G) := by
    intro i j hi hj hij
    have := even hi
    have := even hj
    omega
  have hg : g.coeff 32 = 1 := by
    rw [show g = faceCol (dir 2 1) 32 P from rfl,faceCol_entry (by decide)
      (i := 0) (by simp [wt_idx])]
    simpa [border_coeff,entry] using hp.border_top
  have hd : (g-G).natDegree < 32 := by
    apply GD.degree_drop _ _ (by decide)
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_sub,aux,show g.coeff j = 0 from by
        by_contra h; exact (hit h).2.1.not_gt hj]
      split
      · rw [ite_eq_left (by omega : 8 ≤ j/2),
          Nat.choose_eq_zero_of_lt (by omega : 8 < j/2-8)]
        simp
      rw [sub_zero]
    rw [coeff_sub,hg,aux]
    norm_num
  change g = G
  by_contra he
  have hn := sub_ne_zero.mpr he
  have ho : 16 ≤ (g-G).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hn,map_zero,sub_zero,X_pow_dvd_iff]
    intro j hj
    rw [coeff_sub,aux,ite_eq_right (by omega : ¬8 ≤ j/2),ite_self,sub_zero]
    by_contra h
    exact (hit h).1.not_gt hj
  have hq : 8 ≤ (g-G).rootMultiplicity z := by
    rw [le_rootMultiplicity_iff hn]
    apply dvd_sub
    · exact (le_rootMultiplicity_iff (show g ≠ 0 from
        fun h => one_ne_zero (by rw [← hg,h,coeff_zero]))).mp hr.ge
    rw [show G = expand K 2 (X^8*(X+C (-(z^2)))^8) from rfl,
      map_mul,map_pow,map_pow,map_add,expand_X,expand_C]
    apply dvd_mul_of_dvd_right
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (by simp [IsRoot.def])) _
  have := gap.mass hn hz
  omega

variable [IsAlgClosed K]

theorem Twin.short_top (h : Twin P Q R f J) (hb : Bound (axis 0) P 8)
    (hp : Bound (dir 2 1) P 32) :
    16*(coeffX P 2).coeff 28 = 7*((coeffX P 1).coeff 30)^2 := by
  rw [coeffX_coeff,coeffX_coeff,
    ← faceCol_entry (w := dir 2 1) (d := 32) (by decide) (by simp [wt_idx]) P,
    ← faceCol_entry (w := dir 2 1) (d := 32) (i := 1) (j := 30) (by decide) (by simp [wt_idx]) P]
  have hz := h.leftRoot
  have ho := h.witness (z := 0) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) h.pole
  rcases ho.short_root rfl (p := 2) (by decide) (by decide) hp hb with hm|⟨z,hz,hr⟩
  · have hc (j : ℕ) (hj : j ≠ 32) : (faceCol (dir 2 1) 32 P).coeff j = 0 := by
      by_contra hn
      obtain ⟨d,hd,rfl⟩ := profile_hit (i := 1) hn
      have he : d = idx 0 32 := hm.eq hd
      exact hj (by rw [he,idx_right])
    rw [hc _ (by decide),hc 30 (by decide)]
    ring
  rw [eighth_face hb h.table.monic hz hr,coeff_expand (by decide),coeff_expand (by decide),
    coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_add_C_pow,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

theorem Rows.short_bound (r : Rows P M D E) (hm : Mother f M) (h : Twin P Q R f J)
    (hb : Bound (axis 0) P 8) (hp : Bound (dir 2 1) P 32) :
    (16*E-7*D^2).natDegree ≤ 7 := by
  have hd := r.first_bound hm (k := 4) (quadratic_degree hp rfl)
  have he := r.second_bound (k := 8) (quadratic_degree hp rfl)
  have h₁ : (span K^12*M).natDegree = 26 := by
    rw [natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hm.monic.ne_zero,natDegree_pow,
      span_degree,hm.degree]
  have h₂ : (span K^10).natDegree = 20 := by rw [natDegree_pow,span_degree]
  have e₁ := ((span_monic.pow 12).mul hm.monic).coeff_natDegree
  have e₂ := ((span_monic (K := K)).pow 10).coeff_natDegree
  rw [h₁] at e₁
  rw [h₂] at e₂
  have hx := h.short_top hb hp
  rw [r.first,r.second,coeff_mul_add_eq_of_natDegree_le h₁.le hd,
    coeff_mul_add_eq_of_natDegree_le h₂.le he,e₁,e₂,one_mul,one_mul] at hx
  apply Nat.le_of_lt_succ
  apply GD.degree_drop _ _ (by decide)
  · rw [← map_ofNat C (n := 16),← map_ofNat C (n := 7)]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans he)
      ((natDegree_C_mul_le ..).trans (by rw [natDegree_pow]; omega)))
  rw [coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,sq,coeff_mul_add_eq_of_natDegree_le hd hd,
    ← sq,hx,sub_self]

end J2.TwoTwentyEight
