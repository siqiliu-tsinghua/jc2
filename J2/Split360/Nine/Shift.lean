module

public import J2.Split360.Nine.Transition

/-! # Centers and initial terms for aligned charts -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem Aligned.front (h : Aligned P U t N) (hn : 0<N) :
    ∃ c : K, c ≠ 0 ∧ (border P).comp (C t*X)=C c*border U := by
  obtain ⟨B,W,r,s,g,hb,hw⟩ := h.change
  obtain ⟨T,ht⟩ := g.equal
  have he := congrArg border ht
  rw [map_sub,map_mul,map_mul,map_mul,map_pow,border_x,zero_pow hn.ne',zero_mul,
    sub_eq_zero,mix_border,g.scale,g.offset,map_zero,add_zero,hb,hw] at he
  refine ⟨(border W).eval 0/(border B).eval 0,div_ne_zero g.target g.source,?_⟩
  apply mul_right_cancel₀ (C_ne_zero.mpr g.source)
  rw [he,mul_right_comm,← map_mul,div_mul_cancel₀ _ g.source,mul_comm]

theorem center_mix (r s : K[X]) (a t : K) (P : Plane K) :
    center a (mix r s P)=mix r (r*C a+s-C (t*a)) (center (t*a) P) := by
  rw [center,center,mix,mix,subst_subst,subst_subst,subst_x,map_add,map_mul,subst_along,
    subst_y,subst_along,subst_x,map_add (subst _ _),subst_y,subst_C,map_sub,
    map_add,map_mul along,along_C,along_C]
  ring_nf

theorem Aligned.recenter (h : Aligned P U t N) (a : K) :
    ∃ B W r s, Transition (center (t*a) P) (center a U) B W r s t N := by
  obtain ⟨B,W,r,s,g,hb,hw⟩ := h.change
  have he := map_dvd (center a) g.equal
  rw [map_pow,show center a (x K)=x K from subst_x ..,map_sub,map_mul,map_mul,
    center_mix r s a t] at he
  refine ⟨_,_,_,_,g.unit,g.scale,?_,?_,?_,he⟩
  · rw [eval_sub,eval_add,eval_mul,g.scale,eval_C,g.offset,eval_C,add_zero,sub_self]
  · rw [border_center,hb,C_comp,eval_C];exact g.source
  · rw [border_center,hw,C_comp,eval_C];exact g.target

theorem Separation.heavy_change (h : Separation F H B (t*a))
    (g : Anchor F U V a t J r s) (hp : p.eval 0=t*a) :
    Transition (translateY p H) (center a U) (center a (scaleY r B)) (along s)
      r (r*C a-p) t 48 := by
  have he := map_dvd (center a) (map_dvd (scaleY r) h.precision)
  rw [map_pow,show scaleY r (x K)=x K from subst_x ..,map_pow,
    show center a (x K)=x K from subst_x ..,map_sub,map_mul,g.same,map_sub,
    map_mul,map_mul,show center a (along s)=along s from subst_along ..,
    mul_comm (along s)] at he
  have hx : mix r (r*C a-p) (translateY p H)=center a (scaleY r H) := by
    rw [mix,center,scaleY,translateY,subst_subst,subst_subst,subst_x,subst_x,
      map_add,subst_y,subst_along,map_mul (subst _ _),subst_along,subst_y,map_sub,
      map_mul,along_C]
    ring_nf
  refine ⟨g.second,g.scale,?_,?_,?_,?_⟩
  · rw [eval_sub,eval_mul,g.scale,hp,eval_C,sub_self]
  · rw [border_center,scaleY,border_subst,map_mul,border_along,g.scale,border_y,h.low]
    simp [g.second,g.first]
  · rw [border_along,eval_C];exact g.unit
  rw [hx]
  exact (dvd_sub_comm.mp he)

end J2.Split360.Nine
