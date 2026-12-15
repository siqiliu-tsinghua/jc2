module

public import J2.MovingSeven.Width
public import J2.FourSplit.Inner

/-! # Two nonzero coefficients at a lone sevenfold root -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q Z : Plane K}
  {f : Polynomial K} {J z : K}

structure Lone (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Face 2 3 4 3 16 P Q f J where
  root : f.rootMultiplicity 0 = 7
  small : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1

open OneSixtyEight.Seven (Quotient realize_of)

/-- The fourth residue already detects a lone heavy point, before
lowering its parent. The next coefficient tests the lowered edge. -/
theorem Lone.quotient (h : Lone P Q f J) :
    ∃ Z : Plane K, Bound (axis 0) Z 7 ∧ Bound (inward 1 2) Z (-14) ∧
      x K^8 ∣ y K^7*Q-P*Z ∧ entry Z 5 4 ≠ 0 ∧ (AtIndex P Q 32 100 4 0 → False) := by
  have hr := h.root
  have ht₀ := h.at_zero hr (by decide)
  obtain ⟨P',Q',path,_,ht⟩ := ht₀.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨eP,eQ⟩ := path.trivial ht₀ (by decide)
  subst P' Q'
  have hmon : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hdeg : (border P).natDegree = 32 := by rw [h.first,natDegree_pow,h.degree]
  obtain ⟨B,u,U,m⟩ := preparation hmon hdeg (by decide) (by decide : 0 < 100)
  have hP : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,hr]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet B (u*(y K^7*Q)) 32 8 := by
    apply m.quiet (r := 28) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 2)
      ht.first h₁ (h.source.multiple _)
    · intro i hi t hne hv
      rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
      have := h.small _ hne
      rw [show f.rootMultiplicity t = 1 by omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨Z,hZx,hZ⟩ := m.clear (by decide) (by decide) ha
  have hn : (border P).coeff 14 ≠ 0 := by
    rw [← hP,row_order_zero]
    exact coeff_natTrailingDegree_ne_zero.mpr hmon.ne_zero
  have hw := Moment.bound ht.first h₁ (by rw [wt_inward,idx_left,idx_right]; decide) hn hZx hZ
  obtain ⟨d,hd⟩ := bound_exists Z (axis 1)
  have hg : Quotient P Q Z d.toNat := ⟨⟨hZx,hd.mono (by omega)⟩,hw,hZ⟩
  obtain ⟨u',σ,_,t,hσ⟩ := realize_of h.monic hr h.first h.second ht h.equation h.jn hg
  refine ⟨Z,hZx,hw,hZ,?_,?_⟩
  · intro he
    exact hσ.fifth (by rw [t.z.read 5 4 rfl,he,mul_zero])
  intro h₀
  have he := m.compare (k := 6) (by decide) (by decide) ha hZ (by decide) h₀
  exact hσ.fourth (by rw [t.z.read 4 6 rfl,he,mul_zero])

theorem Lone.impossible (h : Lone P Q f J) (hp : Trapezoid P 1 8 32)
    (hq : Trapezoid Q 1 12 48) (hz : z ≠ 0)
    (hU : border (center z (Moment.tilt 1 8 32 P)) = X^8) : False := by
  obtain ⟨Z,hx,hw,hZ,h₅,_⟩ := h.quotient
  have hu : Bound (dir (-1) 1) (y K^7*Q) 55 :=
    (((bound_y _ _).pow _).mul hq.right).mono (by decide)
  have hc : (border P).coeff 32 ≠ 0 := by
    rw [h.first,← show (f^2).natDegree = 32 by rw [natDegree_pow,h.degree],
      (h.monic.pow 2).coeff_natDegree]
    exact one_ne_zero
  have ht : Trapezoid Z 1 7 23 :=
    ⟨hx,Moment.bound (N := 8) hp.right hu (by rw [wt_dir,idx_left,idx_right]; decide) hc hx hZ⟩
  obtain ⟨a,_⟩ := FourSplit.three hp hq ht (by decide) rfl (k := 7) rfl hZ
  obtain ⟨p,hp₀,h₁,h₂⟩ := arc h.jn hz hU
    (hp.tilt_eqn hq h.equation (j := 2) (by decide))
  have hb : border (translateY p (Moment.tilt 1 8 32 P)) = X^8 := by
    rw [translateY,border_subst,map_add,border_y,border_along,hp₀]
    rwa [border_center] at hU
  have hm := a.shift (by decide) (-p)
  simp only [Moment.move,moveY,map_neg,sub_neg_eq_add] at hm
  have hd := hm.divides (d := 25) (k := 5) (r := 60) (by decide) hb
    (by decide) h₁ h₂ (by decide)
  have he := X_pow_dvd_iff.mp hd 24 (by decide)
  rw [slice_coeff,ht.read (show 5+2 = 7 from rfl) (show 4+24 = 23+1*5 from rfl)] at he
  exact h₅ he

end J2.MovingSeven
