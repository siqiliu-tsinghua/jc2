module

public import J2.ThreeSixty.SixteenTests
public import J2.ThreeSixty.SixteenSplit
public import J2.Path.Apply
public import J2.PairColumns.Only
public import J2.Residue.SingleSeries
public import J2.Residue.Linear

/-! # A light horizontal row kills the linear test on the remaining six-fifths slope -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open SixteenTests
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {T : Plane K}

private theorem fiveBound (g : Branch P Q H z 120 2 3 80 20 5 1 20 4 16)
    (h : Horizontal P Q T 2 3 100 20) (hc : Centered P Q 2 3 100 20 80)
    (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t ≤ 5 := by
  have hi : Inherited (translateX 0 P) 2 5 1 5 := by
    simpa only [translateX,map_zero,add_zero,subst_id,show denominator 20 4 = 5 by decide] using
      g.inherit_step
  have hh := hi.centred (by decide) h (by rw [h.order_zero hc]; decide)
  rw [h.order_zero hc,show Sieve.centredRows 100 20 80 5 = [[80,5,5,5,5]] by decide +kernel,
    List.mem_singleton] at hh
  have hl := h.only_center hc (by decide) _ ht
  by_contra! hn
  have hm := (Opposite.masses_mem _).mpr ⟨t,(GD.root_mem h.ne).mpr (by omega :
    0 < (row T).rootMultiplicity t),rfl⟩
  simp [hh] at hm
  omega

theorem sixteenTwenty (g : Routed P Q H z 2 3 100 20 80 20 5 1 20 4 16 ⟨80,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hl := fiveBound g.toBranch h g.centered
  obtain ⟨U,V,J,w,s⟩ := PairColumns.series g.toBranch (h.minimal.horizontal h.left)
    (by decide) (e := 25) rfl
  have hz := (GD.unit_order g.col_ne (z^5)).trans g.col_order
  have ht (x : K) (hx : x ≠ z^5) : (GD.unitLeading (col H)).rootMultiplicity x ≤ 4 := by
    have hh := Cover.two_orders w.monic.ne_zero hx
    rw [hz,w.degree] at hh
    omega
  have hv : Value (center (z^5) U) (center (z^5) V) 32 512 21 0 := by
    obtain ⟨n,R,hr⟩ := fraction (h.minimal.horizontal h.left).bound (by decide)
      (h.minimal.horizontal_right h.right).bound
    have hm := pow_ne_zero n h.top_orders.1
    obtain ⟨k,hk⟩ := only_denominator h (h.only_center g.centered (by decide)) hr hm
    obtain ⟨B,W,hw,he⟩ := s (j := 0) (N := 512) (by decide) (by rw [pow_zero,one_mul]; exact hr)
    have hi := he.vanish (mul_ne_zero hm h.top_orders.1) hk (by decide) (i := 21)
      (by decide) (w := 5) (fun hn => h.infinity hr hm hn (by decide) (by decide)) (by decide)
    rw [slice_coeff] at hi
    have hv' := localize w hz ht hw (i := 21) (by decide)
    rwa [pow_zero,one_mul,hi] at hv'
  obtain ⟨u,F,L,hc,t,ho,hs⟩ := reachesFifth (w.chart hz (by decide)) hv
  have h₀ := PairColumns.only h Below.start s (fun x hx => by have := hl x hx; omega)
    (by decide) (k := 5) (by decide) (by decide) (i := 21) (N := 512)
    (by decide) (by decide) (fun hw => delay w hz ht t hw)
  have h₁ := PairColumns.only h (Below.succ Below.start h₀) s
    (fun x hx => by have := hl x hx; omega) (by decide) (k := 5) (by decide) (by decide)
    (i := 21) (N := 512) (by decide) (by decide) (fun hw => delay w hz ht t hw)
  have at22 (j : ℕ) (hj : NullResidue P (y K^j*Q) 40) :
      Value (center (z^5) U) (center (z^5) (y K^j*V)) 32 512 22 0 := by
    obtain ⟨B,W,hw,he⟩ := s.read hj (by decide) h.top_orders.1 (i := 22) (N := 512) (by decide)
    rw [← he]
    exact localize w hz ht hw (by decide)
  have hy := at22 1 h₁
  have hx := at22 0 h₀
  rw [pow_one,map_mul] at hy
  rw [pow_zero,one_mul] at hx
  have ha : Value (center (z^5) U) (y K*center (z^5) V) 32 512 22 0 := by
    have eq : center (z^5) (y K) = y K+MvPolynomial.C (z^5) := subst_y _ _
    rw [eq,add_mul] at hy
    convert hy.add (hx.pad (-(z^5)) 0) using 1 <;> simp
  apply finish hc t ho hs (hv.shift (by decide) (by decide : 0 < 1) u)
  have he := (ha.add (hv.pad (-u) 1)).shift (by decide) (by decide : 0 < 1) u
  simpa only [map_add,map_mul,map_pow,subst_y,subst_x,subst_C,shiftY,map_neg,neg_mul,
    pow_one,add_mul,mul_assoc,add_neg_cancel_right,mul_zero,add_zero] using he

end J2.ThreeSixty
