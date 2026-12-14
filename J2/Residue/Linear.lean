module

public import J2.Residue.SimplePole
public import J2.Residue.Mirror
public import J2.Coefficients.Leading

/-! # Linearity of local residues and passage to a common denominator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q U T B D R S : Plane K} {m n N i j : ℕ} {v w : K}

/-- Principal parts with the same local denominator add even if the two
Weierstrass factorizations were constructed independently. -/
theorem Piece.plus (h : Piece P Q B R m N) (g : Piece P T D S m N)
    (he : border B = border D) : Piece P (Q+T) B (R+S) m N := by
  obtain ⟨V,H,Z,U,hc,hp,hq⟩ := h.data
  obtain ⟨W,L,A,Y,_,hP,hT⟩ := g.data
  have hb : x K^N ∣ B-D := by
    apply low_cancel (h.monic.sub g.monic) g.monic (he ▸ hc) (H := V-W)
    exact ⟨A-Z,by linear_combination hP - hp⟩
  obtain ⟨E,hh⟩ := hb
  have hv : x K^N ∣ V-W := by
    apply x_pow_cancel_left g.monic.border_ne
    exact ⟨A-Z-E*V,by linear_combination hP - hp - V*hh⟩
  obtain ⟨F,hf⟩ := hv
  exact ⟨h.monic,h.low.add g.low,V,H+L,Z,U+Y-S*F-L*E,hc,hp,
    by linear_combination hq+hT-S*hf-L*hh⟩

theorem Value.add (h : Value P Q m N i v) (g : Value P T m N i w) :
    Value P (Q+T) m N i (v+w) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨D,S,g,hd,rfl⟩ := g
  exact ⟨B,R+S,h.plus g (hb.trans hd.symm),hb,entry_add ..⟩

theorem Value.pad (h : Value P Q m N i v) (c : K) (j : ℕ) :
    Value P (C c*(x K^j*Q)) m N (i+j) (c*v) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨V,H,Z,U,hc,hp,hq⟩ := h.data
  refine ⟨B,C c*(x K^j*R),⟨h.monic,?_,V,C c*(x K^j*H),Z,C c*(x K^j*U),hc,hp,?_⟩,hb,?_⟩
  · exact ((((bound_x K (axis 1)).pow j).mul h.low).C_mul _).mono (by simp [axis])
  · linear_combination C c*x K^j*hq
  rw [entry_scale,entry_pad]

theorem Value.remove (h : Value P Q m N i v) (H : Plane K) :
    Value P (Q-P*H) m N i v := by
  obtain ⟨B,R,h,hb,hr⟩ := h
  exact ⟨_,_,h.sub_multiple H,hb,hr⟩

/-- Multiplying both sides of a fraction by a polynomial whose local
factor has degree n does not change its residue. -/
theorem Value.enlarge (h : Value P Q m N i v) (g : Value U T n N j w)
    (hm : 0 < m) (hn : 0 < n) : Value (P*U) (Q*U) (m+n) N i v := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨D,S,g,hd,_⟩ := g
  obtain ⟨V,H,Z,A,hc,hp,hq⟩ := h.data
  obtain ⟨W,_,Y,_,hw,hu,_⟩ := g.data
  have h₁ : IsCoprime Polynomial.X (border V) := by
    rw [hb,← Nat.sub_add_cancel hm,pow_succ'] at hc
    exact hc.of_mul_left_left
  have h₂ : IsCoprime Polynomial.X (border W) := by
    rw [hd,← Nat.sub_add_cancel hn,pow_succ'] at hw
    exact hw.of_mul_left_left
  refine ⟨B*D,R*D,⟨h.monic.mul g.monic,(h.low.mul g.monic.bound).mono (by omega),
    V*W,H*W,Z*U+B*V*Y,A*U+(R*V+H*B)*Y,?_,?_,?_⟩,?_,?_⟩
  · rw [map_mul,hb,hd,← pow_add,map_mul]
    exact (h₁.mul_right h₂).pow_left
  · linear_combination U*hp+B*V*hu
  · linear_combination U*hq+(R*V+H*B)*hu
  · rw [map_mul,hb,hd,pow_add]
  rw [← slice_coeff,cross h.low g.monic hm,slice_coeff]

end J2.Residue
