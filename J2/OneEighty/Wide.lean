module

public import J2.Double.Boundary
public import J2.Eightfold.Branch

/-! # The eightfold test for a nonconstant leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.OneEighty
open Double Residue Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z J : K}
  {f W : Polynomial K}

omit [CharZero K] [IsAlgClosed K] in
theorem column42 (g : Column 3 2 15 8 P Q f J)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) : Eightfold.Column P Q f J :=
  ⟨g.monic,by rw [g.deg]; decide,g.root,hs,g.first,g.second,g.jn,g.equation⟩

theorem wide42 (g : Principal 3 2 15 8 6 P Q f W J)
    (hp : CornerBound (dir 1 (↑(3+1:ℕ))) P 6 30)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1) : False := by
  have hn : W.coeff 3 ≠ 0 := by
    obtain ⟨B,R,hr,hb,hw⟩ := g.poly.jet g.pos (by decide : 0 < 30)
    rw [← hw 3 (by decide)]
    exact (column42 g.toColumn hs).residue_of_piece hr hb (by rw [g.deg])
  have hw : W ≠ 0 := fun h => hn (by rw [h,coeff_zero])
  have hd := le_antisymm (g.degree (by decide) (by decide) hp) (le_natDegree_of_ne_zero hn)
  obtain ⟨U,V,h,hb⟩ := g.lower hw hd hp
  have t := column42 h.toColumn hs
  exact t.impossible hb ((t.outer (m := 30) (by rw [h.deg])).1.right (by decide) (by decide)
    h.origin h.pos hb h.poly.height)

theorem exclude42 (h : Branch P Q H z 60 2 3 42 15 3 1 3 2 8)
    (w : Normal P Q 2 3 45 15) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := Poles.principal_of_orders h w rfl (n := 6) rfl (.inl (by decide))
  have hs' : f.rootMultiplicity (-(z^3)) = 1 := by
    rw [ho,neg_add_cancel]; have := h.col_zero; omega
  have hd : Principal 3 2 15 8 6 U V f W J :=
    ⟨⟨g.monic,g.deg,g.root,⟨_,neg_ne_zero.mpr (pow_ne_zero _ h.root_ne),hs'⟩,
      g.first,g.second,g.jn,g.equation,h.edge.dp,g.bound⟩,g.poly,g.top,g.secondHeight⟩
  apply wide42 hd hp
  intro t ht
  rw [ho,← GD.unit_order h.col_ne]
  exact (Eightfold.profile h (.inl ⟨rfl,rfl⟩)).2 _ (by simpa using ht)

end J2.OneEighty
