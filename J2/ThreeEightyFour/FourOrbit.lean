module

public import J2.SevenEight.Model
public import J2.Cluster.Forced
public import J2.Residue.Directional
public import J2.ThreeEightyFour.Table

/-! # A single cubic coordinate at the three centres of width eleven thirds -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open MvPolynomial Residue IntegralAxis TwoRoots SevenEight

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}

theorem prefixes (h : Shifts 3 4 13 4 (center a P) (center a Q) U V)
    (u : Tie U V 3 4 4 11 3) :
    ∃ t b c : K, U = subst (x K) (shift3 a t b c) P ∧
      V = subst (x K) (shift3 a t b c) Q := by
  cases h with
  | refl => exact ⟨0,0,0,by simp [shift3,center],by simp [shift3,center]⟩
  | @push A B F n z path t₀ _ S hz =>
    have hn : n ≤ 3 := by have := S.after t₀ hz u; omega
    obtain ⟨d,r,rfl,rfl⟩ := Sixfold.quadratic path t₀ (by omega)
    have hn' := t₀.ap
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl
    · refine ⟨d+z,r,0,?_,?_⟩
      all_goals
        simp only [shift3,OneForty.near,center,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,
          subst_x,subst_C,map_zero,pow_one]
        congr 2
        ring
    · refine ⟨d,r+z,0,?_,?_⟩
      all_goals
        simp only [shift3,OneForty.near,center,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,
          subst_x,subst_C,map_zero]
        congr 2
        ring
    refine ⟨d,r,z,?_,?_⟩
    all_goals
      simp only [shift3,OneForty.near,center,subst_subst,shiftY,map_add,map_mul,map_pow,subst_y,
        subst_x,subst_C,map_zero]
      congr 2
      ring

def model (e : ℕ) (a t b c : K) (P : Plane K) :=
  translateX t (fold (cub a t b c) (chart 3 (e*16) P))

def track (a b c : K) : Plane K :=
  C a+x K^6*(C b+x K^3*(C c+x K^2*y K))

def ray (a b c : K) : Plane K :=
  let S := C b+x K^3*(C c+x K^2*y K)
  Neg.neg (3*C a⁻¹*y K+3*C a⁻¹^2*x K^4*S*(C c+x K^2*y K)+C a⁻¹^3*x K^7*S^3)

theorem ray_eq (ha : a ≠ 0) (t b c : K) :
    X₀ K^2*embed K (ray a b c) + atPair (base K)
      ((X₀ K)⁻¹^3*embed K (track a b c)+base K t)
      (X₀ K^2*embed K (ray a b c)) (along (cub a t b c)) = (X₀ K)⁻¹^9 := by
  have hx := sx_ne K
  have hn := (map_ne_zero_iff (base K) (base K).injective).mpr ha
  simp only [track,ray,cub,cube,X₀,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat,at_C,at_x,
    along_X,along_C,show ∀ r : K, embed K (C r) = base K r from fun _ => rfl,
    map_inv₀,add_sub_cancel_right]
  field_simp
  ring

theorem chart_at_three (h : Bound (dir 1 1) P e) (g : Grid P 2 3 e) (a t b c : K) :
    atPair (base K) ((X₀ K)⁻¹^9) ((X₀ K)⁻¹^3*embed K (track a b c)+base K t)
      (chart 3 e P) =
      ((X₀ K)⁻¹^3)^e * embed K (zoom 11 3 (subst (x K) (shift3 a t b c) P)) := by
  have hx := sx_ne K
  have he := congrArg (atPair (base K) ((X₀ K)⁻¹^3)
    ((X₀ K)⁻¹^3*embed K (track a b c)+base K t)) (stretch g (by decide))
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex h _ (pow_ne_zero _ (inv_ne_zero hx)),
    dir_zero,dir_one,zpow_neg_one,inv_pow,inv_inv,zpow_natCast] at he
  rw [show 9 = 3*3 by decide,pow_mul,inv_pow]
  rw [he,zoom,subst_subst,subst_x,map_subst]
  rw [map_pow (embed K)]
  congr 3
  simp only [shift3,track,map_add,map_mul,map_pow,subst_C,subst_y,subst_x,
    show ∀ r : K, embed K (C r) = base K r from fun _ => rfl,X₀]
  field_simp
  ring

theorem tilted [CharZero K] (ha : a ≠ 0) (h : Level (dir 1 1) P (e*16))
    (g : Grid P 2 3 (e*16))
    (ht : Bound (inward 11 3) (subst (x K) (shift3 a t b c) P) (-((11:ℤ)*↑(e*4:ℕ))))
    (hs : Starts (subst (x K) (shift3 a t b c) P) (e*4)) :
    Bound (dir 3 (-2)) (model e a t b c P) ↑(4*e:ℕ) ∧
      entry (model e a t b c P) (4*e) (4*e) ≠ 0 := by
  have hh := chart_at_three (e := e*16) (by simpa [Level] using h) g a t b c
  have hx := sx_ne K
  have hi : Cover.readRat (dir 3 (-2)) (model e a t b c P)
      (embed K (track a b c)) (embed K (ray a b c)) =
      ((X₀ K)⁻¹^3)^(e*16) * embed K (zoom 11 3 (subst (x K) (shift3 a t b c) P)) := by
    rw [Cover.readRat,dir_zero,dir_one,neg_neg,zpow_ofNat,
      show X₀ K^(-(3:ℤ)) = (X₀ K)⁻¹^3 by rw [zpow_neg,inv_pow]; rfl,
      model,translateX,at_subst,map_add,at_x,at_C,at_y,fold,at_subst,map_add,at_y,ray_eq ha,at_x]
    exact hh
  have hv : border (ray a b c) = Polynomial.C (-(3*a⁻¹))*Polynomial.X := by
    simp [ray,map_ofNat]
  have hw : border (track a b c) = Polynomial.C a := by simp [track]
  rw [show (11:ℤ)*↑(e*4:ℕ) = ↑(11*(e*4):ℕ) by simp] at ht
  have hz := zoom_eq (a := 11) (b := 3) ht
  let p := border (reindex (inward 11 3) (-↑(11*(e*4):ℕ)) 1 (subst (x K) (shift3 a t b c) P))
  have hval : Cover.OnAxis (embed K (x K)^((4*e:ℕ):ℤ)*Cover.readRat (dir 3 (-2))
      (model e a t b c P) (embed K (track a b c)) (embed K (ray a b c))) p := by
    rw [hi,hz,map_mul,map_pow,zpow_natCast,← pow_mul]
    rw [show 3*(e*16) = 4*e+11*(e*4) by omega,pow_add,inv_pow,inv_pow]
    convert Cover.OnAxis.poly _ using 1
    unfold X₀
    field_simp
    rfl
  have h₁ : Cover.OnAxis (embed K (track a b c)) (Polynomial.C a) := hw ▸ Cover.OnAxis.poly _
  have h₂ : Cover.OnAxis (embed K (ray a b c)) (Polynomial.C (-(3*a⁻¹))*Polynomial.X) :=
    hv ▸ Cover.OnAxis.poly _
  have hb := Cover.OnAxis.bound (by decide) ha (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (inv_ne_zero ha)))
    h₁ h₂ hval
  refine ⟨hb,fun hzero => ?_⟩
  have hv' := Cover.OnAxis.leading hb (by decide) h₁ h₂ hval (i := 4*e) (j := 4*e)
    (by rw [wt_dir,idx_left,idx_right]; omega)
  rw [hzero,zero_mul,zero_mul,show 4*e = e*4 by omega] at hv'
  unfold p at hv'
  rw [border_coeff] at hv'
  have he := Bound.dir_entry ht (by decide) (i := 0) (j := e*4) (u := 0) (by omega)
  exact (mem_support_iff.mp hs.mem) (he.symm.trans hv')

structure Shape (P : Plane K) (e : ℕ) : Prop where
  tilt : Bound (dir 3 (-2)) P ↑(4*e:ℕ)
  corner : entry P (4*e) (4*e) ≠ 0
  top : Bound (dir 1 3) P ↑(e*16:ℕ)
  high : Bound (axis 1) P ↑(e*5:ℕ)
  lead : entry P e (e*5) ≠ 0

theorem rim (h : IntegralAxis.Rim U (m) e) (t : K) (R : Polynomial K) :
    Bound (axis 1) (translateX t (fold R U)) ↑(m:ℕ) ∧
      entry (translateX t (fold R U)) e (m) ≠ 0 := by
  obtain ⟨hw,hm,hs⟩ := h.folded R
  have hd : (slice (fold R U) (m)).natDegree = e := by
    apply le_antisymm _ (Polynomial.le_natDegree_of_ne_zero (by rw [slice_coeff]; exact hm))
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [slice_coeff]
    exact of_not_not fun h => hi.ne' (hs i h)
  have he : (slice (translateX t (fold R U)) (m)).natDegree = e := by
    rw [slice_translateX,Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,hd]
  have hn : slice (translateX t (fold R U)) (m) ≠ 0 := by
    rw [slice_translateX]
    exact mt Polynomial.comp_X_add_C_eq_zero_iff.mp (fun he =>
      hm (by rw [← slice_coeff,he,Polynomial.coeff_zero]))
  refine ⟨hw.translateX_y t,?_⟩
  rw [← slice_coeff]
  exact (congrArg (fun i => (slice (translateX t (fold R U)) (m)).coeff i) he.symm).trans_ne
    (Polynomial.coeff_natDegree.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr hn))


theorem upper (h : Bound (dir 1 1) P ↑(e*16:ℕ)) (g : Grid P 2 3 (e*16)) (a t b c : K) :
    Bound (dir 1 3) (model e a t b c P) ↑(e*16:ℕ) := by
  have hm : Bound (dir 3 1) (chart 3 (e*16) P) ↑(e*16:ℕ) := by
    intro u hu
    have hv := inflateX_mem (by decide : 0 < 3) hu
    rw [stretch g (by decide)] at hv
    obtain ⟨n,hn,eq⟩ := reindex_hit hv
    have hx := congrArg (· 0) eq
    have hy := congrArg (· 1) eq
    have he := h _ hn
    simp only [idx_left,idx_right,wt_dir,Nat.cast_mul,Nat.cast_ofNat] at hx hy he ⊢
    omega
  have hs : Bound (dir 1 3) (x K-C t) 1 :=
    (bound_x K _).sub ((bound_C _ _).mono (by decide))
  have hw : Bound (dir 1 3) (C a⁻¹*(x K-C t)) 1 := (bound_C _ _).mul hs
  have hr : Bound (dir 1 3) (along (cub a t b c)) 3 := by
    simp only [cub,cube,map_sub,map_mul,map_pow,along_X,along_C]
    have h1 := (bound_C (dir 1 3) (3*b*a⁻¹)).mul hw
    have h2 := bound_C (dir 1 3) (3*c*a⁻¹)
    have h3 := hw.pow 3
    simp only [map_mul] at h1 h2
    norm_num only [zero_add,Nat.cast_ofNat,mul_one] at h1 h3
    exact (h3.sub (h1.mono (by decide))).sub (h2.mono (by decide))
  have hf := hm.subst ((bound_y K _).add hr) (bound_x K _)
  exact hf.subst ((bound_x K _).add ((bound_C _ _).mono (by decide))) (bound_y K _)

variable [CharZero K]

theorem folded (ha : a ≠ 0) (h : Level (dir 1 1) P (e*16))
    (g : Side 16 3 (e*16) P)
    (ht : Bound (inward 11 3) (subst (x K) (shift3 a t b c) P) (-((11:ℤ)*↑(e*4:ℕ))))
    (hs : Starts (subst (x K) (shift3 a t b c) P) (e*4))
    (hf : border P = f^e) (hu : f ≠ 0) (ho : f.rootMultiplicity 0 = 1) :
    Shape (model e a t b c P) e := by
  have hl : Bound (dir 1 1) P ↑(e*16:ℕ) := by simpa [Level] using h
  have hm := chart_rim (n := e*5) g (by decide) hl (by decide) (by omega) hf hu ho
  obtain ⟨hd,hne⟩ := rim hm t (cub a t b c)
  obtain ⟨h₁,h₂⟩ := tilted ha h g.grid ht hs
  exact ⟨h₁,h₂,upper hl g.grid a t b c,hd,hne⟩

theorem model_jac (h : UnitFace 3 4 16 13 3 P Q f J) (ha : a ≠ 0) (t b c : K) :
    ∃ j k l v : K, j ≠ 0 ∧ k ≠ 0 ∧
      jac (model 3 a t b c P) (model 4 a t b c Q) =
        C j*(C k*x K^3+C l*x K+C v+y K)^3 := by
  have h₁ := h.low
  have h₂ := h.high
  simp only [Level,dir_one,mul_one] at h₁ h₂
  have hj := chart_source (by decide : 0 < 3) h₁ h₂ h.a.grid h.b.grid h.equation
    (k := 3) (by decide)
  let d := -(J/3)
  have hd : d ≠ 0 := neg_ne_zero.mpr (div_ne_zero h.jn (by norm_num))
  refine ⟨d,a⁻¹^3,-(3*b*a⁻¹)*a⁻¹,-(3*c*a⁻¹),hd,pow_ne_zero _ (inv_ne_zero ha),?_⟩
  rw [model,model,translateX,jac_subst,fold_source _ hj]
  rw [jac_y,map_add,pderiv_C,add_zero,show pderiv 0 (x K) = 1 by simp [x],mul_one]
  simp only [map_add,cub,cube,
    map_sub,map_mul,map_neg,map_pow,along_X,along_C,subst_x,subst_y,subst_C,
    add_sub_cancel_right,d]
  ring_nf

theorem input [IsAlgClosed K] (h : Branch P Q H z 96 3 4 80 16 16 3 16 13 4) :
    ∃ U V : Plane K, Shape U 3 ∧ Shape V 4 ∧
      ∃ j k l v : K, j ≠ 0 ∧ k ≠ 0 ∧ jac U V = C j*(C k*x K^3+C l*x K+C v+y K)^3 := by
  obtain ⟨U,V,J,g⟩ := IntegralAxis.unit h (γ := 19) rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  have ho : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by omega
  obtain ⟨a,hz,hr,_⟩ := Cover.orbit h
  have hp : Cluster.Parent (center a U) 3 16 1 :=
    Cluster.parent_of_order (by decide) g.monic.ne_zero g.first (dvd_of_eq ho) a
  obtain ⟨_,_,path,hc,tie⟩ := (g.toFace.chart (hr a rfl) (by decide)).forced_grid hp
    (grid_one _) (grid_one _)
    (by decide +kernel) (by decide : Nat.Coprime 11 3) (by decide)
  obtain ⟨t,b,c,rfl,rfl⟩ := prefixes path tie
  refine ⟨_,_,?_,?_,model_jac g hz t b c⟩
  · exact folded hz g.low g.a tie.first hc.first g.first g.monic.ne_zero ho
  exact folded hz g.high g.b tie.second hc.second g.second g.monic.ne_zero ho

end J2.ThreeEightyFour.FourOrbit
