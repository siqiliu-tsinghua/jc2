module

public import J2.Split360.Nine.Anchor

/-! # Separation of the heavy and light factors to finite order -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem monic_scale (hp : p.Monic) (hq : q.Monic) (h : p=C z*q) : p=q := by
  have he := congrArg leadingCoeff h
  rw [hp.leadingCoeff,leadingCoeff_mul,leadingCoeff_C,hq.leadingCoeff,mul_one] at he
  rw [h,← he,map_one,one_mul]

theorem Anchor.front (h : Anchor F U V a t J r s) :
    border F=(X-C (t*a))^30*X^6 := by
  have ht := congrArg border h.same
  rw [scaleY,border_subst,map_mul,border_along,h.scale,border_y,map_mul,border_along,
    h.localFace.first] at ht
  have he := congrArg (fun p : K[X] => p.comp (C t⁻¹*X)) ht
  have hi := h.second
  rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,
    one_mul,comp_X,mul_comp,C_comp,pow_comp,mul_comp,pow_comp,pow_comp,sub_comp,X_comp,
    C_comp,show C t⁻¹*X-C a=C t⁻¹*(X-C (t*a)) by
      rw [mul_sub,← map_mul,inv_mul_cancel_left₀ hi],mul_pow,← pow_mul,mul_pow,
    ← pow_mul,mul_pow] at he
  refine monic_scale h.monic.border_monic (((monic_X_sub_C _).pow _).mul (monic_X_pow _))
    (z:=s.eval 0*(t⁻¹)^6*(t⁻¹)^30) ?_
  rw [he]
  simp only [map_mul,map_pow]
  ring

structure Separation (F H B : Plane K) (e : K) : Prop where
  heavy : MonicY H 30
  light : MonicY B 6
  high : border H=(X-C e)^30
  low : border B=X^6
  precision : x K^48 ∣ F-H*B

theorem Anchor.split (h : Anchor F U V a t J r s) :
    ∃ H B, Separation F H B (t*a) := by
  have he : t*a ≠ 0 := mul_ne_zero h.second h.first
  have hc : IsCoprime (X-C (t*a)) X := coprime_linear (by simpa using he)
  obtain ⟨H,B,W,hh,hb,hw,hv,hp⟩ := lift (by decide : 0<30) (by decide : 0<6) h.monic
    ((monic_X_sub_C _).pow _) (by rw [natDegree_pow,natDegree_X_sub_C])
    (monic_X_pow _) (natDegree_X_pow _) h.front hc.pow (by decide : 1≤48)
  exact ⟨H,B,hh,hb,hw,hv,W,by rw [hp,add_sub_cancel_left]⟩

theorem Separation.light_shape (h : Separation F H B (t*a)) (g : Anchor F U V a t J r s) :
    Bound (inward 3 1) B (-(18:ℤ)) := by
  have hd := map_dvd (scaleY r) h.precision
  rw [map_pow,show scaleY r (x K)=x K from subst_x ..,map_sub,map_mul,g.same] at hd
  have he := map_dvd (zoom 3 1) hd
  rw [map_pow,show zoom 3 1 (x K)=x K by simp [zoom],map_sub,map_mul,map_mul,
    zoom_eq (m:=18) g.shape] at he
  have ht : x K^18 ∣ zoom 3 1 (scaleY r H)*zoom 3 1 (scaleY r B) := by
    rw [← sub_sub_cancel (zoom 3 1 (along s)*(x K^18*reindex (inward 3 1) (-(18:ℤ)) 1 U)) (_*_)]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right ..) _) ((pow_dvd_pow _ (by decide)).trans he)
  have hu : border (zoom 3 1 (scaleY r H)) ≠ 0 := by
    rw [zoom_border (by decide) (by decide),scaleY,border_subst,h.high]
    simp [g.first,g.second]
  have hv := x_pow_cancel hu ht
  have hw : zoom 3 1 (scaleY r B)=mix r 0 (zoom 3 1 B) := by
    rw [zoom,pow_one,scaleY,mix,subst_subst,subst_subst,map_zero,add_zero,subst_x,
      subst_x,map_mul,subst_along,subst_y,map_mul,map_pow,subst_x,subst_y]
    ring_nf
  rw [hw] at hv
  exact Moment.order_bound (pull (by rw [g.scale]; exact g.second) hv)

end J2.Split360.Nine
