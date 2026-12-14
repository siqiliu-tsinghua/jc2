module

public import J2.OneFortyFour.Triple
public import J2.TwoFiftySix.Table
public import J2.Residue.AtFace

/-! # Third-order poles at both horizontal points of multiplicity 28 -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftySix
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {z t : K} {A : Polynomial K}

theorem pole (g : Branch P Q H z 64 3 4 28 8 4 1 4 3 3)
    (hp : Top (axis 1) P 24) (hr : Fraction P Q 24 A R)
    (hd : A*slice P 24 ≠ 0) :
    slice R 23 ≠ 0 ∧ (A*slice P 24).rootMultiplicity 0 ≤
      (slice R 23).rootMultiplicity 0 + 3 := by
  obtain ⟨hz,hs⟩ := g.orbit_range (l := 1) (by decide) (by decide +kernel)
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero g
  obtain ⟨U,V,B,W,J,h,hw,hb,hx⟩ :=
    g.face_piece hp (by decide) (e := 8) rfl (by decide : 0 < 40) hr
  rw [expand_one,expand_one] at hx
  have hl : X^5 ∣ slice W 23 := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    by_contra he
    have := (OneFortyFour.active h hs hw (hb.trans h.first) h.monic.ne_zero
      (by decide) hi.le he).1
    omega
  have hn : (slice W 23).coeff 5 ≠ 0 := by
    rw [slice_coeff]
    exact OneFortyFour.fifth h hz (by omega) hs hw hb
  obtain ⟨hn,he⟩ := hx.order hd (by decide : 5 < 40) hl hn
  change (A*slice P 24).rootMultiplicity 0 + 5 ≤ (slice R 23).rootMultiplicity 0 + 8 at he
  exact ⟨hn,by omega⟩

theorem place (h : Horizontal P Q T 3 4 56 8) (ht : 8 < (row T).rootMultiplicity t) :
    (row T).rootMultiplicity t = 28 ∧
    ∃ U w, Branch (translateX t P) (translateX t Q) U w 64 3 4 28 8 4 1 4 3 3 := by
  obtain ⟨U,w,M,B,u,v,D,c,l,p,g,he,hm⟩ := h.routed ht (lo := 256) (hi := 259)
    (by decide) (by decide)
  have hl : track 3 4 56 8 M B u v D c l p (Opposite.masses (row T)) ∈ afterNine 256 259 :=
    List.mem_filter.mpr ⟨g.remaining_mem hm,by simp [Track.nine,nineRow,track]⟩
  rw [to259] at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false,track,Track.mk.injEq,Candidate.mk.injEq,
    Case.mk.injEq,Sieve.Edge.mk.injEq,true_and,show ¬ (8:ℕ) = 16 by decide,
    false_and,and_false] at hl
  rcases hl with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,_⟩
  exact ⟨he.symm,_,_,g.toBranch⟩

theorem first (g : Routed P Q H z 3 4 56 8 28 8 4 1 4 3 3 ⟨28,4,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have hn := (pole g.toBranch hp hr hd).1
  obtain ⟨t,ht,he⟩ := h.large_pole hr ha hn (by decide : 7*8 ≤ 56)
    (by decide : 14+56 < 14*7)
  obtain ⟨ho,U,w,u⟩ := place h ht
  have hh := h.translate t
  have hi := pole u (hh.minimal.horizontal hh.left) (hr.translate t)
  rw [slice_translateX,slice_translateX,← mul_comp] at hi
  have hv := (hi (mt comp_X_add_C_eq_zero_iff.mp hd)).2
  rw [order_comp hd (by simp),order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hv
  change 14*((slice R 23).rootMultiplicity t + 1) + (row T).rootMultiplicity t <
    14*((slice P (3*8))^n*slice P (3*8)).rootMultiplicity t at he
  omega

end J2.TwoFiftySix
