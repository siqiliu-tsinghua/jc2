module

public import J2.TwentyThree.Half
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # Exclusion of both full twenty-threefold columns with a cubic terminal slope -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {H : K[X]} {J z : K} {m A d : ℕ}

theorem Column.at_position (h : Column m 4 P Q R H J) (hm : m = 28 ∨ m = 32)
    (hp : Position m P) : False := by
  obtain ⟨M,t⟩ := h.moments (by decide)
  rcases hp with hp|⟨r,ho⟩|⟨r,ho⟩|r|⟨r,ho⟩|⟨r,ho⟩|⟨e,r,ho⟩|⟨e,r,ho⟩
  · exact h.boundary t hm hp
  · exact r.sharp_center h t hm (.inl ⟨rfl,rfl,ho⟩)
  · exact r.half hm h t ho
  · exact h.small t r.level (by decide) (by omega) (by decide) (by intro; omega)
  · exact r.sharp_center h t hm (.inr ⟨rfl,rfl,ho⟩)
  · exact r.thin h t hm ho (.inl ⟨rfl,rfl⟩)
  · exact r.thin h t hm ho (.inr (.inl ⟨e,rfl,rfl⟩))
  exact r.thin h t hm ho (.inr (.inr ⟨e,rfl,rfl⟩))

theorem Column.impossible (h : Column m 4 P Q R H J) (hm : m = 28 ∨ m = 32) : False := by
  obtain ⟨_,_,_,g,hp⟩ := h.lower hm (by decide : 1 ≤ 4) le_rfl h.table.first
  obtain ⟨_,_,_,r,hr⟩ := g.position hm (by decide) hp
  exact r.at_position hm hr

def light (A m : ℕ) : Prop :=
  ((Sieve.Edge.mk A m 3 1 8 2 23).corners 2 3).all (fun t =>
    decide (t.2.sum < 23+23) && t.2.all fun i => decide (i ≤ 4 ∨ i = 23)) = true

theorem marked (g : Branch P Q G z d 2 3 A m 3 1 8 2 23)
    (hm : m = 28 ∨ m = 32) (hc : light A m)
    {U V : Plane K} (h : Face 2 3 8 2 m U V (GD.unitLeading (col G)) J) :
    Marked m (center (z^3) U) (center (z^3) V)
      ((GD.unitLeading (col G)).comp (X+C (z^3))) J := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 4) (by decide) hc
  refine ⟨h.translate _,?_,?_,by omega,by omega⟩
  · rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  obtain ⟨S,hS⟩ := h.clock
  have := hS.no_resonance (t+z^3)
  have := hl (t+z^3) (by simpa)
  omega

theorem full (h : Branch P Q G z d 2 3 A m 3 1 8 2 23) (hm : m = 28 ∨ m = 32)
    (hc : light A m) (he : 8+1*d = m*4) : False := by
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full h (γ := 4) rfl he
  have b := marked h hm hc g.toFace
  have t : Column m 4 (center (z^3) U) (center (z^3) V)
      (center (z^3) W) ((GD.unitLeading (col G)).comp (X+C (z^3))) L :=
    ⟨g.translate _,b.root,b.light,b.multiple,b.size⟩
  exact t.impossible hm

theorem small_light : light 76 28 := by unfold light; decide +kernel

theorem large_light : light 88 32 := by unfold light; decide +kernel

theorem at312 (g : Branch P Q G z 104 2 3 76 28 3 1 8 2 23) : False :=
  full g (.inl rfl) small_light rfl

theorem at360 (g : Branch P Q G z 120 2 3 88 32 3 1 8 2 23) : False :=
  full g (.inr rfl) large_light rfl

end J2.TwentyThree
