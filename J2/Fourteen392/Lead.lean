module

public import J2.Fourteen392.Panel

/-! # 两处四重根各自的首角正规化 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}


open ClockReduction
variable {u : Finset K}

open Orbit360
variable {E : Plane K} {F D N S M : K[X]} {c d s r η p e : K}

omit [CharZero K] [IsAlgClosed K] in
theorem Panel.scale (h : Panel E G U J d F) (η s : K) :
    Panel (dilate 1 η (s^3) E) (dilate 1 η (s^4) G) (dilate 1 η s U)
      (s^7*η^9*J) (s^12*η^4*d) (C s*F) := by
  refine ⟨fun n k hk => ?_,fun n k hk => ?_,fun n k => ?_,h.first.scale _ _ (by ring),
    fun n => ?_,fun n => ?_,fun n hn => ?_,?_⟩
  · rw [entry_dilate,h.left _ _ hk,mul_zero]
  · rw [entry_dilate,h.right _ _ hk,mul_zero]
  · rw [scale_bracket,h.jac]
    split
    · rename_i hx
      obtain ⟨rfl,rfl⟩ := hx
      ring
    rw [mul_zero]
  · rw [entry_dilate,h.firstColumn,mul_pow,← map_pow,coeff_C_mul]
    ring
  · rw [entry_dilate,h.secondColumn,mul_pow,← map_pow,coeff_C_mul]
    ring
  · rw [scale_power,scale_power,entry_dilate,entry_dilate,h.diagonal n hn]
    ring
  rw [scale_power,scale_power,entry_dilate,entry_dilate,← h.fourth]
  ring

set_option maxHeartbeats 1300000 in
omit [IsAlgClosed K] in
theorem Panel.principal (h : Panel E G U J d F) (hJ : J ≠ 0) (hf : F.coeff 0 = 1) :
    Orbit360.Top E G ∧ J = 2*entry E 0 4*entry G 0 5 := by
  have h₁ : entry E 0 0 = 1 := by
    rw [h.firstColumn,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow]
  have h₂ : entry G 0 0 = 1 := by
    rw [h.secondColumn,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow]
  have le₅ (n : ℕ) (hn : 12+0 < 3*n) := h.left 0 n hn
  have ri₆ (n : ℕ) (hn : 16+0 < 3*n) := h.right 0 n hn
  have hj : J = 2*entry E 0 4*entry G 0 5 := by
    have hx := h.jac 0 9
    norm_num [bracket,Finset.sum_range_succ,le₅,ri₆] at hx
    linear_combination -hx
  refine ⟨?_,hj⟩
  constructor
  · have hx := h.jac 0 1
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 2
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 3
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 4
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 5
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅] at hx
    linear_combination hx/2
  · have hx := h.jac 0 6
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅,ri₆] at hx
    linear_combination hx/2
  · have hx := h.jac 0 7
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅,ri₆] at hx
    linear_combination hx/14
  · have hx := h.jac 0 8
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅,ri₆] at hx
    linear_combination hx/2
  intro hz
  rw [mul_assoc,hz,mul_zero] at hj
  exact hJ hj

omit [IsAlgClosed K] in
theorem Panel.normalize (h : Panel E G U J d F) (hJ : J ≠ 0) (hf : F.eval 0 ≠ 0) :
    ∃ η : K, η ≠ 0 ∧ ∃ z p e,
      Lead (dilate 1 η ((F.eval 0)⁻¹^3) E) (dilate 1 η ((F.eval 0)⁻¹^4) G)
        ((F.eval 0)⁻¹^7*η^9*J) z p e := by
  let s := (F.eval 0)⁻¹
  have hs : s ≠ 0 := inv_ne_zero hf
  have hf' : (C s*F).coeff 0 = 1 := by
    rw [coeff_C_mul,coeff_zero_eq_eval_zero]
    exact inv_mul_cancel₀ hf
  have h₀ := ((h.scale 1 s).principal (by simp [hs,hJ]) hf').1
  obtain ⟨p,e,b,he,hb,h₁,h₂,h₃,_⟩ := TwoHundred.Scalars.read h₀
  let η := e/b
  have hη : η ≠ 0 := div_ne_zero he hb
  refine ⟨η,hη,?_⟩
  obtain ⟨ht,hj⟩ := (h.scale η s).principal (by simp [hs,hη,hJ]) hf'
  let p' := p*η
  let e' := e*η^2
  have he' : e' ≠ 0 := mul_ne_zero he (pow_ne_zero _ hη)
  let E' := dilate 1 η (s^3) E
  have ha : entry E' 0 1 = 3*p' := by
    simp only [E',entry_dilate,pow_zero,one_pow,one_mul,mul_one,p'] at h₁ ⊢
    linear_combination η*h₁
  have hd : entry E' 0 2 = 3*p'^2+e' := by
    simp only [E',entry_dilate,pow_zero,one_pow,one_mul,mul_one,p',e'] at h₂ ⊢
    linear_combination η^2*h₂
  have hc : entry E' 0 3 = p'^3+p'*e'+e' := by
    simp only [E',entry_dilate,pow_zero,one_pow,one_mul,mul_one,p',e'] at h₃ ⊢
    have hy : b*η = e := mul_div_cancel₀ _ hb
    linear_combination η^3*h₃+η^2*hy
  obtain ⟨z,hz⟩ : ∃ z : K, entry E' 0 4 = (z+2)*e'^2/9+p'*e' :=
    ⟨9*(entry E' 0 4-p'*e')/e'^2-2,by field_simp;ring⟩
  unfold Orbit360.Top at ht
  rw [show entry (dilate 1 η (s^3) E) 0 1 = _ from ha,hd,hc] at ht
  obtain ⟨hu,hp,hq,hv,hw,hy,hi,hk⟩ := angle_root ht he' hz
  exact ⟨z,p',e',hu,hp,hq,ha,hd,hc,hz,hv,hw,hy,hi,hk,hj⟩

end J2.Fourteen392
