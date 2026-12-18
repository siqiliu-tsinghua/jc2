module

public import J2.Triple364.Read
public import J2.SevenEight.Model

/-! # A quintic and a septic in quartic coordinates -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open MvPolynomial Residue IntegralAxis TwoRoots
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

structure Folded (P : Plane K) (e : ℕ) : Prop where
  tilt : Bound (dir 5 (-1)) P ↑(2*e:ℕ)
  high : Bound (axis 1) P ↑(e*3:ℕ)
  lead : entry P e (e*3) ≠ 0
  regular : ∃ (R : Polynomial K) (W : Plane K),
    pderiv 1 W = x K^12 ∧ Width 4 W R P 0

def model (e : ℕ) (u t B D L : K) (P : Plane K) :=
  translateX t (fold (quartic u t B D L) (chart 4 (e*13) P))

theorem move_width {W : Plane K} (h : Width 4 W R P 0) (t : K) :
    Width 4 (W-C t) (R.comp (Polynomial.X+Polynomial.C t)) (translateX t P) 0 := by
  obtain ⟨U,hu⟩ := h
  refine ⟨U,?_⟩
  have he : plug (W-C t) (R.comp (Polynomial.X+Polynomial.C t)) = plug W R := by
    rw [plug,← translateX_along,translateX,subst_subst,map_add,subst_x,subst_C,sub_add_cancel,
      subst_y,plug]
  rw [hu,IntegralAxis.read,IntegralAxis.read,he,translateX,at_subst,map_add,at_x,at_C,at_y,map_sub,
    show embed K (C t) = base K t from rfl,sub_add_cancel]

variable [CharZero K]

theorem folded (hu : u ≠ 0) (h : Level (dir 1 1) P (e*13))
    (g : Side 13 4 (e*13) P)
    (ht : Bound (inward 21 5) (near t B D L (center u P)) (-((21:ℤ)*(e*3:ℕ))))
    (hf : border P = f^e) (hn : f ≠ 0) (ho : f.rootMultiplicity 0 = 1) :
    Folded (model e u t B D L P) e := by
  have hl : Bound (dir 1 1) P ↑(e*13:ℕ) := by simpa [Level] using h
  have hm := chart_rim (n := e*3) g (by decide) hl (by decide) (by omega) hf hn ho
  obtain ⟨hd,hne⟩ := SevenEight.rim hm t (quartic u t B D L)
  refine ⟨(bound hu hl g.grid ht).subst
    ((bound_x K _).add ((bound_C _ t).mono (by decide))) (bound_y K _),hd,hne,?_⟩
  obtain ⟨T,hT⟩ := g.arc
  have hw := move_width (read_chart_zero hl g.grid (by decide) (l := 12) rfl
    (quartic u t B D L) hT) t
  exact ⟨_,_,by simp [x,y,along_dy],hw⟩

theorem model_jac (h : UnitFace 5 7 13 9 4 P Q f J) (hu : u ≠ 0) (t B D L : K) :
    ∃ j k l m v : K, j ≠ 0 ∧ v ≠ 0 ∧
      jac (model 5 u t B D L P) (model 7 u t B D L Q) =
        C j*x K^4+C k*x K^2+C l*x K+C m+C v*y K := by
  have h₁ := h.low
  have h₂ := h.high
  simp only [Level,dir_one,mul_one] at h₁ h₂
  have hj := chart_source (by decide : 0 < 4) h₁ h₂ h.a.grid h.b.grid h.equation
    (k := 1) (by decide)
  let d := -(J/4)
  have hd : d ≠ 0 := neg_ne_zero.mpr (div_ne_zero h.jn (by norm_num))
  refine ⟨d*u⁻¹^4,-d*(4*(B*u⁻¹))*u⁻¹^2,-d*(4*(D*u⁻¹))*u⁻¹,
    d*(2*(B*u⁻¹)^2-4*(L*u⁻¹)),d,mul_ne_zero hd (pow_ne_zero _ (inv_ne_zero hu)),hd,?_⟩
  rw [model,model,translateX,jac_subst,fold_source _ hj]
  rw [jac_y,map_add,pderiv_C,add_zero,show pderiv 0 (x K) = 1 by simp [x],mul_one]
  simp only [map_add,pow_one,quartic,map_sub,map_mul,map_neg,map_pow,along_X,along_C,subst_x,
    subst_y,subst_C,add_sub_cancel_right,d]
  ring_nf

theorem input [IsAlgClosed K] (h : Branch P Q H z 52 5 7 39 13 13 4 13 9 3) :
    ∃ U V : Plane K, Folded U 5 ∧ Folded V 7 ∧
      ∃ j k l m v : K, j ≠ 0 ∧ v ≠ 0 ∧
        jac U V = C j*x K^4+C k*x K^2+C l*x K+C m+C v*y K := by
  obtain ⟨U,V,f,J,u,t,B,D,L,g,ho,hz,tie⟩ := prepare h
  refine ⟨_,_,?_,?_,model_jac g hz t B D L⟩
  · exact folded hz g.low g.a tie.first g.first g.monic.ne_zero ho
  exact folded hz g.high g.b tie.second g.second g.monic.ne_zero ho

end J2.Triple364
