module

public import J2.DoubleSeven.Response

/-! # Endpoint interpolation after rescaling by the first angular dilation -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H f g : K[X]}
    {d h a c r s u v m e l q t b z w x y w₀ w₁ J α π₀ π₁ ν₀ ν₁ : K}
open TwoTwentyEight

def panel (a b u v : K) := chord a b + (C u+C v*X)*span K

theorem panel_left (a b u v : K) : Taylor (-1) 0 (panel a b u v) a (a-b+u) (u-v) := by
  constructor <;>
    simp [panel,chord,span,derivative_mul] <;> ring

theorem panel_right (a b u v : K) : Taylor 1 1 (panel a b u v) b (b-a+u+v) (u+2*v) := by
  constructor <;>
    simp [panel,chord,span,derivative_mul] <;> ring

/-- The three polynomials in the two-group case, measured in units
of the scale d at the first endpoint. -/
structure Panels (F G H : K[X]) (d h r s u v m e l q t : K) : Prop where
  mean : F = C d*panel 1 h m e
  variance : var₂ F G = C (d^2)*panel (r-1) (h^2*(u-1)) l 0
  skew : var₃ F G H = C (d^3)*panel (s-3*r+2) (h^3*(v-3*u+2)) q t

theorem Short.panels (w : Short a c F G H)
    (h₀ : Endpoint F G H α J (-1) 0 d π₀ ν₀ r s)
    (h₁ : Endpoint F G H α J 1 1 (d*h) π₁ ν₁ u v) (ha : a = d*e) :
    ∃ l q t, Panels F G H d h r s u v (e*(c-1)) e l q t := by
  have hd := h₀.unit
  let L := var₂ F G
  let N := var₃ F G H
  obtain ⟨l,hl⟩ : ∃ l : K, L.coeff 2 = d^2*l :=
    ⟨_,(mul_div_cancel₀ _ (pow_ne_zero 2 hd)).symm⟩
  obtain ⟨q,hq⟩ : ∃ q : K, N.coeff 2+N.coeff 3 = d^3*q :=
    ⟨_,(mul_div_cancel₀ _ (pow_ne_zero 3 hd)).symm⟩
  obtain ⟨t,ht⟩ : ∃ t : K, N.coeff 3 = d^3*t :=
    ⟨_,(mul_div_cancel₀ _ (pow_ne_zero 3 hd)).symm⟩
  refine ⟨l,q,t,?_,?_,?_⟩
  · rw [w.first,ends,h₀.first,h₁.first,ha]
    simp only [panel,chord,spread,map_mul,map_sub,map_one]
    ring
  · change L = _
    rw [quadratic_ends (p := L) w.variance,hl,ends]
    simp only [L,var₂,panel,chord,eval_sub,eval_pow,h₀.first,h₀.second,h₁.first,h₁.second,
      map_mul,map_sub,map_pow,map_one,map_zero]
    ring
  · change N = _
    rw [cubic_ends (p := N) w.skew,hq,ht,ends]
    simp only [N,var₃,panel,chord,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,
      h₀.first,h₀.second,h₀.third,h₁.first,h₁.second,h₁.third,
      map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring

namespace Panels

theorem left (g : Panels F G H d h r s u v m e l q t) :
    Shape F G H (-1) 0 d r s
      (1-h+m) (r-1-h^2*(u-1)+l) (s-3*r+2-h^3*(v-3*u+2)+q)
      (m-e) l (q-t) := by
  constructor
  · rw [g.mean]
    simpa only [mul_one] using (panel_left 1 h m e).scale d
  · rw [g.variance]
    simpa only [sub_zero] using (panel_left (r-1) (h^2*(u-1)) l 0).scale (d^2)
  · rw [g.skew]
    exact (panel_left _ _ _ _).scale _

theorem right (g : Panels F G H d h r s u v m e l q t) (hn : h ≠ 0) :
    Shape F G H 1 1 (d*h) u v
      ((h-1+m+e)/h) ((h^2*(u-1)-(r-1)+l)/h^2)
      ((h^3*(v-3*u+2)-(s-3*r+2)+q+t)/h^3)
      ((m+2*e)/h) (l/h^2) ((q+2*t)/h^3) := by
  constructor
  · exact ((panel_right 1 h m e).scale d).form g.mean.symm rfl
      (by field_simp) (by field_simp)
  · exact ((panel_right (r-1) (h^2*(u-1)) l 0).scale (d^2)).form g.variance.symm
      (by ring) (by field_simp; ring) (by field_simp; ring)
  · exact ((panel_right (s-3*r+2) (h^3*(v-3*u+2)) q t).scale (d^3)).form g.skew.symm
      (by ring) (by field_simp) (by field_simp)

end Panels

end J2.DoubleSeven
