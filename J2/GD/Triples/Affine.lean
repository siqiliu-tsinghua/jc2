module

public import J2.GD.Triples.Rows

/-! # Affine transport of the cubic factors and the common quadratic law -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

variable {K : Type*} [Field K]
  {A H L B G M : Polynomial K} {x y z s t a b c d u v w r J : K}

def line (t s : K) : Polynomial K := C t * X + C s

theorem affine_cubic (u v w s : K) (ht : t ≠ 0) :
    ∃ a b c : K, (cubic u v w).comp (line t s) = C t^3 * cubic a b c ∧
      t*a = u + 3*s ∧ t^2*b = v + 2*u*s + 3*s^2 := by
  obtain ⟨a,ha⟩ : t ∣ u+3*s := (isUnit_iff_ne_zero.mpr ht).dvd
  obtain ⟨b,hb⟩ : t^2 ∣ v+2*u*s+3*s^2 := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 ht)).dvd
  obtain ⟨c,hc⟩ : t^3 ∣ w+v*s+u*s^2+s^3 := (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 ht)).dvd
  refine ⟨a,b,c,?_,ha.symm,hb.symm⟩
  replace ha := congrArg (C : K →+* Polynomial K) ha
  replace hb := congrArg (C : K →+* Polynomial K) hb
  replace hc := congrArg (C : K →+* Polynomial K) hc
  simp only [map_add,map_pow,map_mul,map_ofNat] at ha hb hc
  simp only [cubic,line,add_comp,pow_comp,mul_comp,C_comp,X_comp]
  linear_combination C t^2 * X^2 * ha + C t * X * hb + hc

theorem affine_derivative (ht : t ≠ 0) (hb : A.comp (line t s) = C t^3 * B) :
    (derivative A).comp (line t s) = C t^2*derivative B := by
  have he' := congrArg derivative hb
  rw [derivative_comp,show derivative (line t s) = C t by simp [line],
    ← map_pow,derivative_C_mul,map_pow] at he'
  apply mul_right_cancel₀ (C_ne_zero.mpr ht)
  linear_combination he'

theorem transport (ht : t ≠ 0) (h : Relation A H L r)
    (hb : A.comp (line t s) = C t^3 * B) (hg : H.comp (line t s) = C t^3 * G)
    (hm : L.comp (line t s) = C t^3 * M) : Relation B G M (r/t^8) := by
  have he := congrArg (fun p => Polynomial.comp p (line t s)) (show _ = _ from h)
  simp only [sub_comp,mul_comp,ofNat_comp,C_comp,hb,hg,hm] at he
  rw [affine_derivative ht hb,affine_derivative ht hg,affine_derivative ht hm] at he
  unfold Relation
  apply mul_left_cancel₀ (pow_ne_zero 8 (C_ne_zero.mpr ht))
  rw [show C t^8*C (r/t^8) = C r by rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ ht)]]
  linear_combination he

theorem Law.change (ht : t ≠ 0) (hb : A.comp (line t s) = C t^3 * B)
    (hm : L.comp (line t s) = C t^3 * M) (hz : t*x+s = z) (h : Law J A L z v) :
    Law (J/t^2) B M x v := by
  have hd := affine_derivative ht hb
  have he := congrArg (eval x) hm
  replace hd := congrArg (eval x) hd
  simp only [eval_comp,line,eval_add,eval_mul,eval_pow,eval_X,eval_C,hz] at he hd
  obtain ⟨hn,a,ha,hv⟩ := h
  rw [he,hd] at hv
  refine ⟨right_ne_zero_of_mul (he.symm.trans_ne hn),a/t^2,?_,?_⟩
  · unfold Mark at *
    field_simp
    linear_combination ha
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 6 ht)
    linear_combination hv

theorem normalize [CharZero K] (hr : Relation A H L r) (hn : r ≠ 0)
    (ha : A.Monic) (hh : H.Monic) (hl : L.Monic)
    (da : A.natDegree = 3) (dh : H.natDegree = 3) (dl : L.natDegree = 3) :
    ∃ a b c d t s : K, t ≠ 0 ∧ Shape a b c d ∧
      A.comp (line t s) = C t^3 * cubic (a-1) b (c-d) ∧
      L.comp (line t s) = C t^3 * cubic a b c := by
  obtain ⟨u,v,w,rfl⟩ := as_cubic ha da
  obtain ⟨h,i,j,rfl⟩ := as_cubic hh dh
  obtain ⟨a,b,c,rfl⟩ := as_cubic hl dl
  let t := a-u
  have ht : t ≠ 0 := sub_ne_zero.mpr (different hr hn).symm
  let s := (v-b)/(2*t)
  have hs : 2*t*s = v-b := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) ht)
  obtain ⟨a',b',c',hL,he,hf⟩ := affine_cubic a b c s ht
  obtain ⟨u',v',w',hA,hu,hv⟩ := affine_cubic u v w s ht
  obtain ⟨h',i',j',hH,_,_⟩ := affine_cubic h i j s ht
  have h₁ : u' = a'-1 := by
    apply mul_left_cancel₀ ht
    unfold t at *
    linear_combination hu-he
  have h₂ : v' = b' := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    unfold t at *
    linear_combination hv-hf-hs
  rw [h₁,h₂,show w' = c'-(c'-w') by ring] at hA
  exact ⟨_,_,_,_,_,_,ht,shape (transport ht hr hA hH hL),hA,hL⟩

theorem transform_factors (ht : t ≠ 0)
    (ha : ((X-C x)*((X-C y)*(X-C z))).comp (line t s) = C t^3*B) :
    ∃ p q r : K, t*p+s = x ∧ t*q+s = y ∧ t*r+s = z ∧
      B = (X-C p)*((X-C q)*(X-C r)) := by
  have he (a : K) : ∃ p : K, t*p+s = a ∧ (X-C a).comp (line t s) = C t*(X-C p) := by
    obtain ⟨p,hp⟩ : t ∣ a-s := (isUnit_iff_ne_zero.mpr ht).dvd
    have hh : t*p+s = a := by rw [← hp,sub_add_cancel]
    refine ⟨p,hh,?_⟩
    rw [sub_comp,X_comp,C_comp,← hh,map_add,map_mul,line]
    ring
  obtain ⟨p,hp,hp'⟩ := he x
  obtain ⟨q,hq,hq'⟩ := he y
  obtain ⟨r,hr,hr'⟩ := he z
  refine ⟨_,_,_,hp,hq,hr,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 (C_ne_zero.mpr ht))
  rw [← ha,mul_comp,mul_comp,hp',hq',hr']
  ring

end J2.GD.Triples
