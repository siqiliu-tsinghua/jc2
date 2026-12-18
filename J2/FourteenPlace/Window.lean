module

public import J2.FourteenPlace.Read
public import J2.MomentLimit.Regular
public import J2.OneSixtyFive.Quotients

/-! # Clearing the light root and recovering all five common orders -/

@[expose] public section
noncomputable section
namespace J2.FourteenPlace
open Polynomial Residue Fourteen Moment

variable {K : Type*} [Field K] {P Q H Z : Plane K}
    {f g A B W R S : K[X]} {v c J z : K} {i j k n : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem window (t : Column P Q f J) (hp : (slice P 60).eval 0 = 1) :
    ∃ Z, Window P Q Z := by
  obtain ⟨U,u,m⟩ := Moment.model t.hp hp 300
  have hT := t.end_form.1
  have hP : (border P).rootMultiplicity 0 = 56 := by
    rw [t.first,order_pow t.monic.ne_zero,t.root]
  have h₂ : Bound (inward 1 5) (y K^11*Q) (-81) :=
    (((bound_y _ _).pow _).mul hT.second).mono (by decide)
  have hb : Moment.Quiet U (along u*(y K^11*Q)) 60 6 := by
    apply m.quiet (r := 81) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 5)
      hT.first h₂ (t.source.multiple _)
    · intro i hi z hz hl
      have h₁ := other_order t.monic.ne_zero t.root hz
      rw [t.degree] at h₁
      rw [t.first,order_pow t.monic.ne_zero] at hl ⊢
      rw [show f.rootMultiplicity z = 1 by omega]
      omega
    · intro i hi
      omega
    · decide
  obtain ⟨Z,hZy,hZx,hZ⟩ := m.clear (by decide) (by decide) ((bound_y_pow _ _).mul t.hq) hb
  have hz := Moment.bound hT.first h₂ (k := 56) (by rw [wt_inward,idx_left,idx_right]; decide)
    (OneSixtyFive.Seven.first_coeff hP (by rw [t.first]; exact pow_ne_zero _ t.monic.ne_zero)) hZx hZ
  exact ⟨Z,⟨hZx,hZy.mono (by decide)⟩,hz,hZ⟩

theorem Window.complete (h : Window P Q Z) (t : Column P Q f J)
    (hp : Frame 4 P) (hq : Frame 5 Q)
    (h₀ : (slice P 60).eval 0 = 1) (h₁ : (slice Q 75).eval 0 = 1)
    (ht : (slice P 60).natDegree = 12) (hz : z ≠ 0) (ho : (slice P 60).rootMultiplicity z = 12) :
    Regular P Q f J := by
  have hx : Box P 12 60 := ⟨hp.box.left,t.hp⟩
  have hy : Box Q 15 75 := ⟨hq.box.left,t.hq⟩
  have hw : Box (y K^11) 0 11 := ⟨((bound_y _ _).pow _).mono (by decide),bound_y_pow _ _⟩
  obtain ⟨hR,hS⟩ := hx.read_pair (hw.mul hy) h.box (by decide) rfl rfl h.div
  rw [hw.turn_mul hy,turn_y,pow_zero,one_mul] at hR hS
  obtain ⟨hv,hs⟩ := h.values t.toMarked hp hq
  let p := slice (Moment.turn 5 26 Z) 1
  have hi (hzero : p.coeff 20 = 0) : p = 0 := by
    have hh : entry Z 4 6 = 0 := by
      rwa [show entry Z 4 6 = p.coeff 20 from
        ((slice_coeff ..).trans (h.box.read rfl rfl)).symm]
    ext j
    rw [coeff_zero]
    rcases lt_trichotomy j 20 with hl|rfl|hl
    · have hj : Moment.Order (Moment.turn 12 60 P) (Moment.turn 15 75 Q) 60 75 1 := by
        rw [Moment.Order,hx.turn_eqn hy (i := 25) t.equation (j := 1) (by decide)]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact hR.zero_unit (by decide) (hx.turn_top h₀)
        (show Moment.Power _ _ 60 75 1 from ⟨_,75,1,by simp,by decide,hj⟩)
        (by decide) (by omega)
    · exact hzero
    by_cases hj : j = 21
    · subst j
      rw [show p.coeff 21 = entry Z 4 5 from (slice_coeff ..).trans (h.box.read rfl rfl)]
      exact hv hh
    unfold p
    rw [slice_coeff]
    by_contra he
    obtain ⟨d,hd,heq⟩ := Moment.turn_hit (m := 5) (M := 26) (P := Z) (d := idx j 1)
      (MvPolynomial.mem_support_iff.mpr he)
    have hh' := h.deep _ hd
    rw [wt_inward] at hh'
    rw [idx_eq_iff] at heq
    omega
  have hj : (slice (Moment.turn 5 26 Z) 0).coeff 25 ≠ 0 := by
    rw [slice_coeff,h.box.read (i := 5) (j := 1) rfl rfl]
    exact hs
  obtain ⟨p,hh⟩ := MomentLimit.rectangle hx hy (u := 25) t.equation t.jn
    (k := 1) (by decide) h₀ h₁ ht hz ho (by decide) (d := 5) (by decide)
    rfl rfl (by decide) hR hS (i := 20) (by decide) hi (j := 25) (by decide) (fun _ => hj)
  obtain ⟨q,hq',hd⟩ := truncate_shift (by decide) hh
  refine ⟨t.toMarked,⟨hp,hq⟩,?_⟩
  rw [hp.narrow_eq hx]
  exact (hp.narrow_bound hx).swap hq' hd

end J2.FourteenPlace
