module

public import J2.ElevenLink.Frame
public import J2.Path.Apply
public import J2.TwoForty.InnerEleven
public import J2.TwoForty.Twelfth

/-! # Vanishing of the fourth coefficient of the cubic moment above an elevenfold root -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

open Moment OneSixtyFive.Seven

namespace Frame
variable (h : Frame B v P Q f J)
include h

private theorem zero (hl : 13 ≤ B) (hn : 3*v+3 ≤ B) (a : Trapezoid T v 4 (B+5))
    (hd : x K^5 ∣ y K^5*Q-P*T) : entry T 4 1 = 0 := by
  have hp : (border P).coeff (3*B) = 1 := by
    rw [h.first,← show (f^3).natDegree = (3*B) by rw [natDegree_pow,h.degree]]
    exact (h.monic.pow _).coeff_natDegree
  let U := Moment.tilt v 9 (3*B) P
  let V := Moment.tilt v 12 (4*B) Q
  have hh := h.p.tilt_eqn h.q h.equation (j := 1) (by decide)
  have hj : Order U V (3*B+v*9) (4*B+v*12) (2*(v:ℤ)+1) := by
    refine ⟨MvPolynomial.C (-J)*y K,?_⟩
    dsimp only [U,V]
    rw [hh,Nat.cast_one,show (↑(3*B+v*9:ℕ):ℤ)+↑(4*B+v*12:ℕ)-v-1*v-1 =
      ↑(3*B+v*9:ℕ)+↑(4*B+v*12:ℕ)-(2*(v:ℤ)+1) by ring,pow_one]
    ring
  have hj' : Power U V (3*B+v*9) (4*B+v*12) (2*(v:ℤ)+1) := by
    simpa only [pow_one,mul_one] using hj.power 1
  have hA := tilt_mark h.p h.q a (by decide) rfl (by omega) hd
  have hv := hA.zero_unit (i := B+4+v*4) (by decide) (h.p.top hp) hj' (by omega) (by omega)
  rw [slice_coeff,a.read (i := 4) (j := 1) rfl (by omega)] at hv
  exact hv

theorem moment_of_height (hl : 13 ≤ B) (hn : 3*v+3 ≤ B) : Value P (y K^3*Q) 33 40 4 0 := by
  have ht := TwoForty.ElevenFace.tie h.toFace h.mark.root
  have hp : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hd : (border P).natDegree = (3*B) := by rw [h.first,natDegree_pow,h.degree]
  obtain ⟨U,u,U',m⟩ := preparation hp hd (by omega) (by decide : 0 < 300)
  have hP : (border P).rootMultiplicity 0 = 33 := by
    rw [h.first,order_pow h.monic.ne_zero,h.mark.root]
  have h₁ : Bound (inward 1 4) (y K^5*Q) (-49) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet U (u*(y K^5*Q)) (3*B) 5 := by
    apply m.quiet (r := 49) (by omega) hP (by decide : 0 < 1) (by decide : 0 < 4)
      ht.first h₁ (h.source.multiple _)
    · intro i hi z hz hl
      rw [h.first,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.first,order_pow h.monic.ne_zero] at hl
        have := h.mark.simple _ hz
        omega]
      omega
    · intro i hi; omega
    · decide
  obtain ⟨A,hAx,hA⟩ := m.clear (by omega) (by decide) ha
  have hy : Bound (dir (-(v:ℤ)) 1) (y K^5) 5 := ((bound_y _ _).pow _).mono (by simp)
  have hh : (border P).coeff (3*B) = 1 := hd ▸ hp.coeff_natDegree
  have t : Trapezoid A v 4 (B+5) := ⟨hAx,(Moment.bound h.p.right (hy.mul h.q.right)
    (k := (3*B)) (by rw [wt_dir,idx_left,idx_right]; simp) (hh.trans_ne one_ne_zero) hAx hA).mono (by omega)⟩
  have hm : Prepared P U u U' (3*B) 40 :=
    ⟨m.monic,m.fiber,m.constant,(pow_dvd_pow _ (by decide : 40 ≤ 300)).trans m.unit,
      (pow_dvd_pow _ (by decide : 40 ≤ 300)).trans m.repr⟩
  obtain ⟨D,R,hw,hb⟩ := Residue.prepared hp hd (by omega) (by decide : 0 < 40) (y K^3*Q)
  have hc := hm.compare (k := 1) (Q := y K^3*Q) (by omega) (l := 5) (by decide)
    (by rwa [← mul_assoc (y K^_),← pow_add]) (Z := A) (by rwa [← mul_assoc (y K^_),← pow_add])
    (i := 4) (by decide) (show AtIndex P (y K^3*Q) (3*B) 40 4 (entry R 4 (3*B-1)) from ⟨_,_,hw,rfl⟩)
  have hv := hw.select_power (show (border D).rootMultiplicity 0 = 33 by rw [hb,hP]) (by decide)
    (by omega) (i := 4) (by decide) (h.source.multiple (y K^3)) (by
      intro z hz _
      rw [hb,h.first,order_pow h.monic.ne_zero]
      have := h.mark.simple z hz
      norm_num
      omega)
  have he : entry R 4 ((3*B)-1) = 0 := hc.symm.trans (h.zero hl hn t hA)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

end Frame

theorem Frame.moment (h : Frame 15 1 P Q f J) : Value P (y K^3*Q) 33 40 4 0 :=
  h.moment_of_height (by decide) (by decide)

theorem eleventh (g : Routed P Q H z 3 4 54 18 42 15 3 1 3 2 11
    ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 15+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 72 54 18 42 15 4 1 3 18 3 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame g.toBranch s g.centered rfl rfl (by decide) ⟨by decide,hz,hs⟩
  exact TwoForty.ElevenFace.impossible h.toFace h.mark.root (by decide) (by decide)
    h.mark.simple h.moment

end J2.ElevenLink
