module

public import J2.Split360.Nine.FortyFive

/-! # Clearing the two poles with a common degree-six scaling -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}

structure Normalized (P : Plane K) (b u : K) (F : Plane K) : Prop where
  monic : MonicY F 36
  bound : Bound (dir 1 7) F 252
  same : scaleY (pair b^3) F = along (pair b^18)*(MvPolynomial.C u*P)

omit [IsAlgClosed K] [CharZero K] in
theorem pair_ne (b : K) : pair b ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)

omit [IsAlgClosed K] [CharZero K] in
theorem pair_deg (b : K) : (pair b).natDegree=2 := by
  rw [pair,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]

omit [IsAlgClosed K] [CharZero K] in
theorem normalization (hp : Bound (axis 1) P ↑(36:ℕ)) (hd : Bound (dir 1 1) P ↑(216:ℕ))
    (hs : slice (MvPolynomial.C u*P) 36=pair b^90)
    (he : scaleY (pair b^3) H=along (pair b^18)*(MvPolynomial.C u*P)) :
    Normalized P b u H := by
  have hh (j : ℕ) : (pair b^3)^j*slice H j=pair b^18*slice (MvPolynomial.C u*P) j := by
    rw [← slice_scaleY,he,slice_along_mul]
  refine ⟨⟨?_,?_⟩,?_,he⟩
  · intro t ht
    rw [wt_axis]
    have hn : slice H (t 1) ≠ 0 := by
      intro h
      have hz := congrArg (fun f : K[X] => f.coeff (t 0)) h
      rw [slice_coeff,entry,idx_eta,coeff_zero] at hz
      exact MvPolynomial.mem_support_iff.mp ht hz
    by_contra! hu
    have hx := hh (t 1)
    rw [(hp.C_mul u).slice_zero hu,mul_zero] at hx
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (pair_ne _))) hn hx
  · apply mul_left_cancel₀ (pow_ne_zero 36 (pow_ne_zero 3 (pair_ne b)))
    rw [hh,hs,mul_one,← pow_mul,← pow_add]
  intro t ht
  rw [wt_dir]
  have hn : (slice H (t 1)).coeff (t 0) ≠ 0 := by
    rw [slice_coeff,entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp ht
  have hg := hh (t 1)
  have hh' : slice H (t 1) ≠ 0 := by intro h; rw [h,coeff_zero] at hn;contradiction
  have hc := congrArg natDegree hg
  rw [natDegree_mul (pow_ne_zero _ (pow_ne_zero _ (pair_ne _))) hh',natDegree_pow,
    natDegree_pow,pair_deg] at hc
  have hh'' : slice (MvPolynomial.C u*P) (t 1) ≠ 0 := by
    intro he'
    rw [he',mul_zero] at hg
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (pair_ne _))) hh' hg
  rw [natDegree_mul (pow_ne_zero _ (pair_ne _)) hh'',natDegree_pow,pair_deg] at hc
  have h₀ := leadingCoeff_ne_zero.mpr hh''
  rw [leadingCoeff,slice_coeff] at h₀
  have h₁ := hd.C_mul u _ (MvPolynomial.mem_support_iff.mpr h₀)
  rw [wt_dir,idx_left,idx_right] at h₁
  have h₂ := le_natDegree_of_ne_zero hn
  omega

theorem Board.normalized (h : Board P Q T b u v J) : ∃ F, Normalized P b u F := by
  have hh := h.horizontal
  have hy := (hh.minimal.horizontal hh.left).bound
  have hs (z : K) (hz : z=0 ∨ z=b) (j : ℕ) :
      (X-C z)^(3*j) ∣ pair b^18*slice (MvPolynomial.C u*P) j := by
    obtain ⟨U,a,g⟩ := site12 hh h.centered (t:=z)
      (by rcases hz with rfl|rfl; exact hh.order_zero h.centered; exact h.second)
    have ha : (X-C z)^18 ∣ pair b^18 := by
      apply pow_dvd_pow_of_dvd
      apply dvd_iff_isRoot.mpr
      rcases hz with rfl|rfl <;> simp [pair]
    have hp : (X-C z)^(3*j-18) ∣ slice (MvPolynomial.C u*P) j := by
      rw [slice_scale]
      apply dvd_mul_of_dvd_right
      by_cases hn : slice P j=0
      · rw [hn]; exact dvd_zero _
      rw [← le_rootMultiplicity_iff hn,show (slice P j).rootMultiplicity z =
        ((slice P j).comp (X+C z)).rootMultiplicity 0 from by
          rw [order_comp hn (by simp)];simp]
      rw [row_order_zero,← slice_translateX]
      apply xt_of_dvd (by rw [slice_translateX]; exact mt comp_X_add_C_eq_zero_iff.mp hn)
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [slice_coeff]
      by_contra ht
      have hv := g.leading_left.bound _ (MvPolynomial.mem_support_iff.mpr ht)
      rw [wt_mixed,idx_left,idx_right] at hv
      omega
    exact (pow_dvd_pow _ (by omega : 3*j ≤ 18+(3*j-18))).trans
      (by rw [pow_add];exact mul_dvd_mul ha hp)
  have hk : Bound (axis 1) (along (pair b^18)*(MvPolynomial.C u*P)) ↑(36:ℕ) :=
    ((along_bound _).mul (hy.C_mul u)).mono (by decide)
  obtain ⟨H,hH⟩ := scaleY_dvd (pow_ne_zero 3 (pair_ne b)) hk (by
    intro j _
    rw [← pow_mul,slice_along_mul,pair,mul_pow]
    have hm := coprime_linear (v:=X-C b) (z:=(0:K)) (by simp [h.left])
    rw [map_zero,sub_zero] at hm
    have hu := hs 0 (.inl rfl) j
    rw [map_zero,sub_zero] at hu
    exact hm.pow.mul_dvd hu (hs b (.inr rfl) j))
  refine ⟨H,normalization hy (total_bound hh.data.left) ?_ hH⟩
  have hc := h.chart.first
  rw [← pow_mul] at hc
  rw [← coeffX_zero,topRow] at hc
  · exact hc
  · exact hy.C_mul _
  · rfl

end J2.Split360.Nine
