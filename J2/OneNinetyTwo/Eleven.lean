module

public import J2.Eleven.Regular
public import J2.Light.Turn
public import J2.Poles.PrincipalPlace
public import J2.OneNinetyTwo.Table

/-! # The elevenfold angle with a nonconstant highest row -/

@[expose] public section
noncomputable section
namespace J2.OneNinetyTwo
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {f W : Polynomial K} {J z : K}

omit [CharZero K] [IsAlgClosed K] in
theorem eleven_column (h : Principal 3 4 3 2 12 11 9 P Q f W J) : Eleven.Column P Q f J :=
  ⟨h.monic,h.deg,h.root,h.first,h.second,h.jn,h.equation⟩

theorem inverse (h : Principal 3 4 3 2 12 11 9 P Q f W J)
    (hb : Bound (axis 0) P 9) (hz : z ≠ 0) (ho : (slice P 36).rootMultiplicity z = 9) :
    False := by
  have g := eleven_column h
  have hp : Eleven.Frame 3 P := ⟨⟨hb,h.poly.height⟩,g.tie.first⟩
  have hq : Eleven.Frame 4 Q :=
    ⟨⟨h.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hb,
      h.secondHeight⟩,g.tie.second⟩
  obtain ⟨p,hp'⟩ := hp.box.regular hq.box (i := 19) g.equation g.jn
    (j := 1) (by decide) h.top hz ho (by decide) (by decide) (l := 4) rfl (by decide +kernel)
  obtain ⟨q,hq',hd⟩ := truncate_shift (by decide) hp'
  obtain ⟨u,hu,hh⟩ := hp.bound.swap hq' hd
  exact g.exclude_shift hp hq hu hh

theorem eleven (h : Branch P Q H z 48 3 4 33 12 3 1 3 2 11)
    (w : Normal P Q 3 4 36 12) : False := by
  obtain ⟨U,V,f,W,J,g,hp,_,hr⟩ := principal_with_orders h w rfl (n := 9) rfl (.inl (by decide))
  have hn : W.coeff 3 ≠ 0 := by
    obtain ⟨B,R,hw,he,hb⟩ := g.poly.jet g.pos (by decide : 0 < 40)
    rw [← hb 3 (by decide)]
    exact (eleven_column g).pole hw he
  obtain ⟨U',V',g',hu,he⟩ := g.lower_preserve hn (by decide) hp
  obtain ⟨t,ht,ho⟩ := principal_place h w (by decide) g.top g.poly.origin hr
  exact inverse g' hu ht (he ▸ ho)

end J2.OneNinetyTwo
