module

public import J2.Split360.Nine.Angular

/-! # The ramified monic factor and its two conjugate centers -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem paired_scale (h : p.Monic) (ht : t ≠ 0)
    (he : p.comp (C t*X)=C c*(TwoTen.Ten.pair a b)^3) :
    p=((X-C (t*b))*(X+C (t*b)))^15 := by
  have hh := congrArg (fun q : K[X] => q.comp (C t⁻¹*X)) he
  rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,mul_inv_cancel₀ ht,map_one,
    one_mul,comp_X,mul_comp,C_comp,pow_comp,TwoTen.Ten.pair,mul_comp,C_comp,pow_comp,
    mul_comp,sub_comp,add_comp,X_comp,C_comp,
    show C t⁻¹*X-C b=C t⁻¹*(X-C (t*b)) by rw [mul_sub,← map_mul,inv_mul_cancel_left₀ ht],
    show C t⁻¹*X+C b=C t⁻¹*(X+C (t*b)) by rw [mul_add,← map_mul,inv_mul_cancel_left₀ ht]] at hh
  refine monic_scale h (((monic_X_sub_C _).mul (monic_X_add_C _)).pow _)
    (z:=c*a^6*(t⁻¹)^30) ?_
  rw [hh]
  simp only [map_mul,map_pow]
  ring

variable [CharZero K]

theorem Aligned.angle (h : Aligned P (TwoTen.Ten.left U) t 66) (hp : MonicY P 30)
    (ht : t ≠ 0) (ha : a ≠ 0) (g : TwoTen.Ten.Stage U V a b) :
    Angle P (t*b) := by
  obtain ⟨c,_,he⟩ := h.front (by decide)
  rw [g.first] at he
  have h₁ := h.terminal (a:=b) (g.term b (.inl rfl)).first
  have h₂ := h.terminal (a:=-b) (g.term (-b) (.inr rfl)).first
  rw [mul_neg] at h₂
  refine ⟨mul_ne_zero ht g.nz,hp,paired_scale hp.border_monic ht he,h₁.1,h₂.1,h₁.2 ?_⟩
  obtain ⟨u,L,hu,hl,hf⟩ := g.form ha (.inl rfl)
  exact Test.form hf hu hl

theorem Separation.angle [IsAlgClosed K]
    (h : Separation F H B (t*a)) (g : Anchor F U V a t J r s) (hp : p.eval 0=t*a) :
    ∃ Q b, zoom 1 2 (translateY p H)=x K^30*Q ∧ Angle Q b := by
  have hc := g.localFace.translate a
  rw [mul_comp,pow_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,mul_comm] at hc
  obtain ⟨b,hw⟩ := TwoTen.Ten.stage_face hc g.first
  have hh := h.heavy_change g hp
  obtain ⟨Q,hq,ho⟩ := hh.zoomed (n:=2) (by decide) (m:=30) (by decide) (zoom_eq hw.tie.first)
  have he := zoom_inward (by decide : 0<2) (m:=30) ⟨_,hq⟩
  have hm := monic_zoom (a:=1) (move_monic h.heavy p) he
  have hd := zoom_eq he
  have hx := mul_left_cancel₀ (pow_ne_zero 30 (MvPolynomial.X_ne_zero 0)) (hd.symm.trans hq)
  refine ⟨Q,t*b,hq,Aligned.angle ho ?_ g.second g.first hw⟩
  rw [← hx]
  exact hm

end J2.Split360.Nine
