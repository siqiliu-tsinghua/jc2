module

public import J2.FourSplit.Reverse
public import J2.OneSixtyEight.Nonzero
public import J2.Moment.Prepare
public import J2.Poles.Face

/-! # The sevenfold angular obstruction under the degree-eight reciprocal cap -/

@[expose] public section
noncomputable section
namespace J2.FourSplit
open Polynomial Residue Moment Cluster

variable {K : Type*} [Field K] {P Q U V G : Plane K}
  {A B C' : Polynomial K} {i j d : ℕ} {z v : K}
variable [CharZero K] [IsAlgClosed K] {f : Polynomial K} {J : K}
open OneSixtyEight.Seven (Quotient realize_of)

structure Inner (P Q : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Face 2 3 4 3 12 P Q f J where
  root : f.rootMultiplicity 0 = 7
  small : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  leftCap : Trapezoid P 2 8 24
  rightCap : Trapezoid Q 2 12 36

theorem Inner.impossible (h : Inner P Q f J) (ht' : z ≠ 0)
    (hU : border (center z (Moment.tilt 2 8 24 P)) = X^8)
    (hV : border (center z (Moment.tilt 2 12 36 Q)) = X^12) : False := by
  have hr := h.root
  have hs := h.small
  have ht₀ := h.at_zero hr (by decide)
  obtain ⟨P',Q',path,_,ht⟩ := ht₀.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨eP,eQ⟩ := path.trivial ht₀ (by decide)
  subst P' Q'
  have hmon : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hdeg : (border P).natDegree = 24 := by rw [h.first,natDegree_pow,h.degree]
  obtain ⟨B,u,U,m⟩ := preparation hmon hdeg (by decide) (by decide : 0 < 100)
  have hP : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,hr]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet B (u*(y K^7*Q)) 24 8 := by
    apply m.quiet (r := 28) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 2)
      ht.first h₁ (h.source.multiple _)
    · intro i hi t hne hv
      rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
      have := hs _ hne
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
  have hy : Bound (dir (-2) 1) (y K^7*Q) 43 :=
    (((bound_y _ _).pow _).mul h.rightCap.right).mono (by decide)
  have hc : (border P).coeff 24 ≠ 0 := by
    rw [← hdeg,hmon.coeff_natDegree]; exact one_ne_zero
  have hz : Trapezoid Z 2 7 19 :=
    ⟨hZx,Moment.bound h.leftCap.right hy (by rw [wt_dir,idx_left,idx_right]; decide) hc hZx hZ⟩
  have hg : Quotient P Q Z 33 := ⟨hz.box,hw,hZ⟩
  obtain ⟨u',σ,_,t,hσ⟩ := realize_of h.monic hr h.first h.second ht h.equation h.jn hg
  have hd := constraint h.leftCap h.rightCap h.equation h.jn hz hw hZ ht' hU hV
  apply hσ.det
  rw [t.z.read 5 4 rfl,t.z.read 6 2 rfl,t.z.read 7 0 rfl]
  linear_combination u'^2*hd

end J2.FourSplit
