module

public import J2.Eightfold.MotherRows

/-! # Two inverse sums for three points carrying two labels -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] 

open scoped Classical

omit [CharZero K] in
/-- The two roots carrying the same label are listed first. -/
theorem repeated {s : Finset K} (hs : s.card = 3) (k : K → K)
    (hk : ∀ z ∈ s, k z ^ 2 + k z + 7 = 0) :
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ s = {u,v,w} ∧ k u = k v := by
  classical
  obtain ⟨u,v,w,hu,hv,hw,rfl⟩ := Finset.card_eq_three.mp hs
  have hm {x y} (hx : x ∈ ({u,v,w} : Finset K)) (hy : y ∈ ({u,v,w} : Finset K))
      (hh : k x ≠ k y) : k x + k y + 1 = 0 := by
    apply (mul_eq_zero.mp (show (k x - k y)*(k x+k y+1) = 0 by
      linear_combination hk x hx - hk y hy)).resolve_left (sub_ne_zero.mpr hh)
  by_cases he : k u = k v
  · exact ⟨u,v,w,hu,hv,hw,rfl,he⟩
  by_cases hf : k u = k w
  · exact ⟨u,w,v,hv,hu,hw.symm,by ext; simp; tauto,hf⟩
  refine ⟨v,w,u,hw,hu.symm,hv.symm,by ext; simp; tauto,?_⟩
  linear_combination hm (by simp) (by simp) he - hm (by simp) (by simp) hf

variable {u v w m b e d q : K}

omit [CharZero K] in
/-- Lagrange interpolation in the original coordinate. -/
theorem inverse_sums (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w)
    (hU : m*u+b ≠ 0) (hV : m*v+b ≠ 0) (hW : m*w+b ≠ 0)
    (he : q*(m*u+b)^2 = e*((u-v)*(u-w)))
    (hf : q*(m*v+b)^2 = e*((v-u)*(v-w)))
    (hg : q*(m*w+b)^2 = d*((w-u)*(w-v))) :
    let r := (m*w+b)/(m*u+b)
    let s := (m*w+b)/(m*v+b)
    e*(r+s) = -d ∧ e*(r^2+s^2) = -d := by
  have hx {x y : K} (hn : m*x+b ≠ 0) (hx : x ≠ w)
      (hi : q*(m*w+b)^2 = d*((w-x)*(w-y)))
      (hj : q*(m*x+b)^2 = e*((x-y)*(x-w))) :
      e*((m*w+b)/(m*x+b))^2*(x-y) = d*(y-w) := by
    field_simp
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (m*x+b)^2 * hi - (m*w+b)^2 * hj
  have ha := hx hU hv hg he
  have hb := hx hV hw (by rw [mul_comm (w-v),← hg]) hf
  dsimp only
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hW (sub_ne_zero.mpr hu))
    have ha' : e*((m*w+b)/(m*u+b))*(u-v)*(m*w+b) = d*(v-w)*(m*u+b) := by
      rw [← ha]; field_simp
    have hb' : e*((m*w+b)/(m*v+b))*(v-u)*(m*w+b) = d*(u-w)*(m*v+b) := by
      rw [← hb]; field_simp
    linear_combination ha' - hb'
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hu)
    linear_combination ha - hb

theorem sums {a c : K} (ha : a ≠ 0) (hc : c ≠ 0)
    (he : e^2+e+7 = 0) (hd : d^2+d+7 = 0)
    (h₁ : e*(1/a+1/c) = -d) (h₂ : e*((1/a)^2+(1/c)^2) = -d) :
    (a+c = -1 ∧ a*c = 1) ∨ (a+c = 2*e ∧ 7*(a*c) = 12*e-14) := by
  have hn : e ≠ 0 := by intro h; rw [h] at he; norm_num at he
  field_simp at h₁ h₂
  have h₃ : d*(d+e)*(a*c) = 2*e^2 := by
    apply mul_left_cancel₀ (mul_ne_zero ha hc)
    linear_combination (d*a*c-e*(a+c))*h₁ + e*h₂
  by_cases h : d = e
  · subst d
    have hc' : a*c = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) (pow_ne_zero 2 hn))
      linear_combination h₃
    refine Or.inl ⟨?_,hc'⟩
    apply mul_left_cancel₀ hn
    linear_combination h₁ - e*hc'
  have hs : d+e+1 = 0 :=
    (mul_eq_zero.mp (show (d-e)*(d+e+1) = 0 by
      linear_combination hd - he)).resolve_left (sub_ne_zero.mpr h)
  have hp : d*e = 7 := by linear_combination e*hs - he
  right
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination h₁ + h₃ - d*a*c*hs
  · linear_combination a*c*e*d*hs - a*c*hp - e*h₃ - 2*(e-1)*he

/-- The zero of the affine remainder gives the origin. -/
theorem mark_shape (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w)
    (hU : m*u+b ≠ 0) (hV : m*v+b ≠ 0) (hW : m*w+b ≠ 0)
    (h : e^2+e+7 = 0) (i : d^2+d+7 = 0)
    (he : q*(m*u+b)^2 = e*((u-v)*(u-w)))
    (hf : q*(m*v+b)^2 = e*((v-u)*(v-w)))
    (hg : q*(m*w+b)^2 = d*((w-u)*(w-v))) :
    let a := (m*u+b)/(m*w+b)
    let c := (m*v+b)/(m*w+b)
    m ≠ 0 ∧ ((a+c = -1 ∧ a*c = 1) ∨ (a+c = 2*e ∧ 7*(a*c) = 12*e-14)) := by
  obtain ⟨h₁,h₂⟩ := inverse_sums hu hv hw hU hV hW he hf hg
  have hs := sums (div_ne_zero hU hW) (div_ne_zero hV hW) h i
    (by simpa only [one_div,inv_div] using h₁) (by simpa only [one_div,inv_div] using h₂)
  refine ⟨?_,hs⟩
  intro hm
  subst m
  simp only [zero_mul,zero_add] at hW hs
  rw [div_self hW] at hs
  rcases hs with ⟨h₀,_⟩ | ⟨h₀,h₁⟩
  · norm_num at h₀
  · apply (show (9 : K) ≠ 0 by norm_num)
    linear_combination h₁ - 6*h₀

end J2.Eightfold
