module

public import J2.Eleven.Regular
public import J2.Light.Turn
public import J2.Poles.PrincipalBound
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
  have hh := g.poly.nonzero
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root (slice U (3*12))
    (degree_ne_of_natDegree_ne (n := 0) (by rw [g.top]; decide))
  have ht' : t ≠ 0 := by
    intro he'
    rw [IsRoot,he',g.poly.origin] at ht
    exact one_ne_zero ht
  apply inverse g' hu ht'
  change (slice U' (3*12)).rootMultiplicity t = _
  rw [he]
  have h₁ := (rootMultiplicity_pos hh).mpr ht
  have h₂ := (order_le_degree (slice U (3*12)) t).trans_eq g.top
  obtain ⟨T,hT⟩ := w.horizontal_data
  obtain ⟨α,_,ha,_,hf,_⟩ := hT.powers
  have h₃ := h.step_root (w.minimal.horizontal w.left) ha hf hT.ne t
  have h₄ := hr t ht'
  change (slice U (3*12)).rootMultiplicity t = (row (stripe P (3*12))).rootMultiplicity t at h₄
  rw [hf,map_mul,row_C,map_pow,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr ha)
    (pow_ne_zero _ hT.ne)),rootMultiplicity_C,order_pow hT.ne] at h₄
  omega

end J2.OneNinetyTwo
