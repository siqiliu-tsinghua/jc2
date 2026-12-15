module

public import J2.TwoNinetyFour.Reverse
public import J2.Poles.Forced
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.GD.SwapResidue
public import J2.GD.LinearResidue

/-! # A missing coefficient of a linear fractional power excludes (84,294) -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R U V H : Plane K} {f : Polynomial K} {z J : K}

variable [CharZero K]

theorem end_four {A B W l m : Polynomial K} {u L : K}
    (h : GD.Terminal 2 7 4 7 5 A B l m u L)
    (hw : W.degree < 28) (he : W.coeff 27 = 0) (hd : B ∣ X*A^5-W) : False := by
  obtain ⟨a,ha,ht⟩ := h.bracket
  have hθ := GD.theta_le 7 2 l m
  rw [ht,natDegree_C_mul ha,natDegree_X_pow] at hθ
  have hl : l.natDegree = 1 := by
    have := h.small.low
    have := h.large.low
    omega
  obtain ⟨T,hT⟩ := GD.jet_exists 3 3 (by decide : 0 < 2) h.jet.base
  apply hT.linear_nonzero hl (by decide) (by decide : 2 < 3)
  exact h.swap_missing (w := 1) (p := 5) (j := 1) (d := 2) (by decide) (by decide)
    (by decide) (by decide) rfl rfl hw he (by simpa using hd) hT

variable [IsAlgClosed K]

theorem column (h : Face 2 7 14 6 7 P Q f J)
    (hp : Level (dir 1 2) P 14) (hq : Level (dir 1 2) Q 49)
    (hz : f.rootMultiplicity z = 4) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (a := 24) (b := 7)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,b,c,T,hc⟩ := cubic_swap path
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have form := t.endForm h' path h.first h.second (h.centered z) hF (d := 2) rfl
    (by decide) rfl
  obtain ⟨_,_,ht⟩ := form.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 5) rfl
  have hw : Carry (center z Q) (center z (P^5)) V (U^5) a (MvPolynomial.C b+
      x K*(MvPolynomial.C c+x K*T)) := by rw [map_pow]; exact hc 5
  obtain ⟨W,hW,hb⟩ := cubic_test z a b c T
  obtain ⟨D,hd,hr,hdiv⟩ := hw.leading (reversed h hp hq hz hl a b c)
    (by decide) t.ap t.bp t.second (t.first.inward_power 5) hW rfl (by decide) form.db
  rw [hb,t.first.initial_power] at hdiv
  exact end_four ht hd (hr.trans (zero_mul _)) hdiv

theorem first (g : Branch P Q H z 42 2 7 35 7 7 1 14 6 4) : False := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g (γ := 8) rfl rfl
  obtain ⟨U,V,t,hp,hq⟩ := lower h hz
  exact column t hp hq hz hl

end J2.TwoNinetyFour
