module

public import J2.SevenEight.Cubic

/-! # Bounds, regularity and the source in cubic coordinates -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}

structure Folded (P : Plane K) (e : ℕ) : Prop where
  tilt : Bound (dir 4 (-1)) P e
  high : Bound (axis 1) P ↑(e*3:ℕ)
  lead : entry P e (e*3) ≠ 0
  regular : ∃ (R : Polynomial K) (W : Plane K),
    pderiv 1 W = x K^9 ∧ Width 3 W R P 0

theorem move_width {W : Plane K} (h : Width 3 W R P 0) (t : K) :
    Width 3 (W-C t) (R.comp (Polynomial.X+Polynomial.C t)) (translateX t P) 0 := by
  obtain ⟨U,hu⟩ := h
  refine ⟨U,?_⟩
  have he : plug (W-C t) (R.comp (Polynomial.X+Polynomial.C t)) = plug W R := by
    rw [plug,← translateX_along,translateX,subst_subst,map_add,subst_x,subst_C,sub_add_cancel,
      subst_y,plug]
  rw [hu,IntegralAxis.read,IntegralAxis.read,he,translateX,at_subst,map_add,at_x,at_C,at_y,map_sub,
    show embed K (C t) = base K t from rfl,sub_add_cancel]

theorem rim (h : IntegralAxis.Rim U (e*3) e) (t : K) (R : Polynomial K) :
    Bound (axis 1) (translateX t (fold R U)) ↑(e*3:ℕ) ∧
      entry (translateX t (fold R U)) e (e*3) ≠ 0 := by
  obtain ⟨hw,hm,hs⟩ := h.folded R
  have hd : (slice (fold R U) (e*3)).natDegree = e := by
    apply le_antisymm _ (Polynomial.le_natDegree_of_ne_zero (by rw [slice_coeff]; exact hm))
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [slice_coeff]
    exact of_not_not fun h => hi.ne' (hs i h)
  have he : (slice (translateX t (fold R U)) (e*3)).natDegree = e := by
    rw [slice_translateX,Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,hd]
  have hn : slice (translateX t (fold R U)) (e*3) ≠ 0 := by
    rw [slice_translateX]
    exact mt Polynomial.comp_X_add_C_eq_zero_iff.mp (fun he =>
      hm (by rw [← slice_coeff,he,Polynomial.coeff_zero]))
  refine ⟨hw.translateX_y t,?_⟩
  rw [← slice_coeff]
  exact (congrArg (fun i => (slice (translateX t (fold R U)) (e*3)).coeff i) he.symm).trans_ne
    (Polynomial.coeff_natDegree.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr hn))

variable [CharZero K]

theorem folded (ha : a ≠ 0) (h : Level (dir 1 1) P (e*10))
    (g : Side 10 3 (e*10) P)
    (ht : Bound (inward 13 4) (subst (x K) (shift3 a t b c) P) (-((13:ℤ)*↑(e*3:ℕ))))
    (hf : border P = f^e) (hu : f ≠ 0) (ho : f.rootMultiplicity 0 = 1) :
    Folded (model e a t b c P) e := by
  have hl : Bound (dir 1 1) P ↑(e*10:ℕ) := by simpa [Level] using h
  have hm := chart_rim (n := e*3) g (by decide) hl (by decide) (by omega) hf hu ho
  obtain ⟨hd,hne⟩ := rim hm t (cub a t b c)
  refine ⟨tilted ha h g.grid ht,hd,hne,?_⟩
  obtain ⟨T,hT⟩ := g.arc
  have hw := move_width (read_chart_zero hl g.grid (by decide) (l := 9) rfl (cub a t b c) hT) t
  exact ⟨_,_,by simp [x,y,along_dy],hw⟩

theorem model_jac (h : UnitFace 7 8 10 7 3 P Q f J) (ha : a ≠ 0) (t b c : K) :
    ∃ j k l v : K, j ≠ 0 ∧ v ≠ 0 ∧
      jac (model 7 a t b c P) (model 8 a t b c Q) =
        C j*x K^3+C k*x K+C l+C v*y K := by
  have h₁ := h.low
  have h₂ := h.high
  simp only [Level,dir_one,mul_one] at h₁ h₂
  have hj := chart_source (by decide : 0 < 3) h₁ h₂ h.a.grid h.b.grid h.equation
    (k := 1) (by decide)
  let d := -(J/3)
  have hd : d ≠ 0 := neg_ne_zero.mpr (div_ne_zero h.jn (by norm_num))
  refine ⟨d*a⁻¹^3,-d*(3*b*a⁻¹)*a⁻¹,-d*(3*c*a⁻¹),d,mul_ne_zero hd
    (pow_ne_zero _ (inv_ne_zero ha)),hd,?_⟩
  rw [model,model,translateX,jac_subst,fold_source _ hj]
  rw [jac_y,map_add,pderiv_C,add_zero,show pderiv 0 (x K) = 1 by simp [x],mul_one]
  simp only [map_add,pow_one,cub,cube,
    map_sub,map_mul,map_neg,map_pow,along_X,along_C,subst_x,subst_y,subst_C,
    add_sub_cancel_right,d]
  ring_nf

theorem input [IsAlgClosed K] (h : Branch P Q H z 40 7 8 30 10 10 3 10 7 3) :
    ∃ U V : Plane K, Folded U 7 ∧ Folded V 8 ∧
      ∃ j k l v : K, j ≠ 0 ∧ v ≠ 0 ∧ jac U V = C j*x K^3+C k*x K+C l+C v*y K := by
  obtain ⟨U,V,J,g⟩ := IntegralAxis.unit h (γ := 13) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have ho : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  obtain ⟨_,_,path,_,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 13 4) (by decide)
  obtain ⟨t,b,c,rfl,rfl⟩ := prefixes path tie
  refine ⟨_,_,?_,?_,model_jac g hz t b c⟩
  · exact folded hz g.low g.a tie.first g.first g.monic.ne_zero ho
  exact folded hz g.high g.b tie.second g.second g.monic.ne_zero ho

end J2.SevenEight
