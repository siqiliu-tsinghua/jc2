module

public import J2.Eightfold.Products

/-! # Coordinates centered at the third pole -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K} {h l m n e f : K} {r s d t : K}

namespace Pencil

structure Place (F V : K[X]) (u v w r s d t : K) : Prop where
  rn : r ≠ 0
  sn : s ≠ 0
  dn : d ≠ 0
  tn : t ≠ 0
  x : u = w+d*(-s^2)
  y : v = w+d*r^2
  first : res F V u = t*r
  second : res F V v = t*s
  third : res F V w = t

omit [CharZero K] in
theorem coordinate (p : Pencil F V B D u v w h l m) :
    ∃ r s d t : K, Place F V u v w r s d t ∧ (r^2+s^2)*(1-3*m) = 3*l-1 := by
  let t := res F V w
  let r := res F V u / t
  let s := res F V v / t
  have ht : t ≠ 0 := p.last.nz
  have hr : r ≠ 0 := div_ne_zero p.left.nz ht
  have hs : s ≠ 0 := div_ne_zero p.middle.nz ht
  have h₁ : res F V u = t*r := (mul_div_cancel₀ _ ht).symm
  have h₂ : res F V v = t*s := (mul_div_cancel₀ _ ht).symm
  have hx := p.left.residue
  have hy := p.middle.residue
  have hz := p.last.residue
  rw [h₁,p.roots.deriv] at hx
  rw [h₂,p.roots.rotate.deriv] at hy
  rw [p.roots.rotate.rotate.deriv] at hz
  have he : r^2*(u-w)+s^2*(v-w) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) (sub_ne_zero.mpr p.roots.uv))
    linear_combination hx-hy
  let d := (v-w)/r^2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr p.roots.vw) (pow_ne_zero _ hr)
  have hv : d*r^2 = v-w := div_mul_cancel₀ _ (pow_ne_zero _ hr)
  have hu : u = w+d*(-s^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    linear_combination he + s^2*hv
  refine ⟨r,s,d,t,⟨hr,hs,hd,ht,hu,by linear_combination -hv,h₁,h₂,rfl⟩,?_⟩
  apply mul_left_cancel₀ p.unit
  change t^2*((w-u)*(w-v)) = _ at hz
  linear_combination -(r^2+s^2)*hz - hx + t^2*(u-w)*he

structure Coords (r s l m c e f : K) : Prop where
  total : 7*(r^2+s^2) = c
  left : tagShift l m e
  right : tagShift m l f
  cases : (c = -7 ∧ e = 0 ∧ f = 0) ∨
    (c = 8-3*l ∧ e = 6*l-6 ∧ f = -6*l ∧ l^2-l+1 = 0)

theorem coords (p : Pencil F V B D u v w h l m)
    (hc : (r^2+s^2)*(1-3*m) = 3*l-1) :
    ∃ c e f, Coords r s l m c e f := by
  have hm : 1-3*m ≠ 0 := (mul_ne_zero_iff.mp p.last.unit).2
  have hl := p.left.label
  by_cases h : l = m
  · subst m
    refine ⟨-7,0,0,?_,by simp [tagShift],by simp [tagShift],.inl ⟨rfl,rfl,rfl⟩⟩
    apply mul_right_cancel₀ hm
    linear_combination 7*hc
  have he : l+m-1 = 0 :=
    (mul_eq_zero.mp (show (l-m)*(l+m-1) = 0 by
      linear_combination hl - p.last.label)).resolve_left (sub_ne_zero.mpr h)
  have hm' : m = 1-l := by linear_combination he
  subst m
  refine ⟨8-3*l,6*l-6,-6*l,?_,?_,?_,.inr ⟨rfl,rfl,rfl,hl⟩⟩
  · apply mul_right_cancel₀ hm
    linear_combination 7*hc + 9*hl
  · unfold tagShift
    linear_combination (180*l-96)*hl
  · unfold tagShift
    linear_combination (-180*l+84)*hl

end Pencil

end J2.Eightfold
