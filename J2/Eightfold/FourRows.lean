module

public import J2.Eightfold.Secant

/-! # The four homogeneous rows in the coefficients of the cubic -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F V B D R G : K[X]} {u v w a b c : K} {h l m n e f : K} {r s d t : K}

namespace Pencil

structure FourRows (r s q e f a b c g : K) : Prop where
  top : g ≠ 0
  mass : r*cubic a b c g (-s^2)+s*cubic a b c g (r^2)+a = 0
  left : test (-s^2) (r^2) 0 r s 1 (leftY r s q e) (scale r s q) a b c g = 0
  right : test (r^2) 0 (-s^2) s 1 r (rightY r s q e) (scale r s q) a b c g = 0
  center : test 0 (-s^2) (r^2) 1 r s (centerY r s q f) (scale r s q) a b c g = 0

theorem rows (p : Pencil F V B D u v w h l m) (q : Place F V u v w r s d t)
    {j : K} (hc : Coords r s l m j e f) :
    ∃ a b c g, FourRows r s j e f a b c g := by
  obtain ⟨a,b,c,g,hg,he⟩ := expansion p.product.degree q.dn w
  obtain ⟨hx,hy,hz⟩ := p.ordinates q hc
  have hw : w = w+d*0 := by ring
  have hw' : res F V w = t*1 := by rw [q.third,mul_one]
  refine ⟨a,b,c,g,hg,?_,
    constraints p.roots p.product he q.tn q.x q.y hw q.first q.second hw' hx,
    constraints p.roots.rotate p.product he q.tn q.y hw q.x q.second hw' q.first hy,
    constraints p.roots.rotate.rotate p.product he q.tn hw q.x q.y hw' q.first q.second hz⟩
  have h₀ : D.eval w = a := by simpa [cubic] using he.eval 0
  have hm := p.product.mass p.roots
  rw [q.first,q.second,q.third,q.x,q.y,he.eval,he.eval,h₀] at hm
  apply mul_left_cancel₀ q.tn
  linear_combination hm

end Pencil

end J2.Eightfold
