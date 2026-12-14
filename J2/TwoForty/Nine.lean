module

public import J2.Poles.NestedSplit
public import J2.TwoForty.Mixed
public import J2.Poles.ParentSide
public import J2.Path.SingleOrbit

/-! # The ninefold parent and its sevenfold child -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem nine {γ : ℕ} (g : ParentColumn P Q 36 60 27 3 γ)
    (h : Chart P Q 3 5 12 3 9) : False := by
  let A := fun U V : Plane K => ∃ f J, InnerSeven U V f J
  have t : Nested P Q 27 45 A :=
    single_nested h (by decide +kernel) (d := 3) (e := 2) (j := 7) (by decide +kernel)
      (fun hf h₀ hs hp hq => ⟨_,_,hf,h₀,hs,hp,hq⟩)
  have hs : Stable A := by
    rintro U V i a hi ⟨f,J,w⟩
    exact ⟨f,J,w.toFace.shear a hi,w.root,w.simple,diagonal_shift w.hp a,diagonal_shift w.hq a⟩
  obtain ⟨_,_,⟨f,J,w⟩,hp,hq⟩ := g.cap t hs (N := 300) (j := 6) (i := 25) (d := 9) (e := 15)
    (by rintro U V ⟨f,J,w⟩ hv; exact w.pole hv rfl) rfl rfl rfl rfl
  exact w.impossible hp hq

theorem eleventh (h : Branch P Q H z 48 3 5 36 12 4 1 12 3 9) : False := by
  obtain ⟨U,V,R,J,t,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  have g := t.translate (z^4)
  have hr : ((GD.unitLeading (col H)).comp (X+C (z^4))).rootMultiplicity 0 = 9 := by
    rw [order_comp t.monic.ne_zero (by rw [map_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,
      GD.unit_order h.col_ne,h.col_order]
  refine nine (γ := 5) ⟨by decide,by decide,by decide,by decide,by decide,⟨_,g.table⟩,
    ?_,?_,?_,J,g.jn,g.equation⟩ (g.at_zero hr (by decide))
  · rw [g.second]; exact pow_ne_zero _ g.monic.ne_zero
  · rw [g.first,order_pow g.monic.ne_zero,hr]
  intro a ha
  have hh := Cover.two_orders g.monic.ne_zero ha
  rw [hr,g.degree] at hh
  rw [g.first,order_pow g.monic.ne_zero]
  omega

theorem fourth (h : PositiveSide P Q H 3 5 48 36 12 24 9 4 1 3 12 3) : False := by
  obtain ⟨_,_,g,t⟩ := side_parent h (γ := 5) rfl rfl (by decide) (by decide) (by decide)
  exact nine g t

end J2.TwoForty
