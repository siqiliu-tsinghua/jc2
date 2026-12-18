module

public import J2.Seven360.Double.Marks

/-! # Comparing the leading forms of the third, sixth, ninth and twelfth moments -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


variable {Y : ℕ → K[X]} {F : K[X]} {u v : ℕ → K} {β b : K}

structure Relations (x y t a d h r : K) (f : ℕ → K) : Prop where
  one : f 1 = 2*x*y*t*a^4
  three : f 3 = x^2*t*f 1
  four : f 4 = 2*y*d*t^3*a^5
  six : f 6 = 3*x^2*t*f 4
  nine : f 9-4*x^2*t*f 7 = x*y*d^2*h*t^6*a^6
  twelve : f 12-6*x^2*t*f 10 = y*d^3*r*t^8*a^7

set_option maxHeartbeats 620000 in
omit [CharZero K] [IsAlgClosed K] in
theorem Global.relations (g : Global F Y z w u v β b) :
    ∃ d h h' r r' : K, d ≠ 0 ∧ marks h r ∧ marks h' r' ∧
      Relations z (u 0) (F.eval 0) β d (h+h') (r+r') (fun j => (Y j).eval β) := by
  obtain ⟨hw,hz,hv⟩ := g.opposite
  obtain ⟨d,h,r,hd,hm,h₁,h₂,h₃⟩ := g.left.higher
  obtain ⟨e,h',r',_,hm',he₁,he₂,he₃⟩ := g.right.higher
  have he : e = -d := by
    rw [hv,g.opposite_first,h₁] at he₁
    apply mul_left_cancel₀ g.left.nz
    linear_combination he₁
  subst e
  have one := g.exact_central hw 1 0 (by decide) (by decide)
  have three := g.exact_central hw 1 1 (by decide) (by decide)
  have four := g.exact_central hw 0 2 (by decide) (by decide)
  have six := g.exact_central hw 0 3 (by decide) (by decide)
  have nine := g.exact_central hw 1 4 (by decide) (by decide)
  have twelve := g.exact_central hw 0 6 (by decide) (by decide)
  norm_num [central,major,pole,jump,g.point,hv,hw,g.opposite_first,h₁,h₂,h₃,he₂,he₃]
    at one three four six nine twelve
  refine ⟨d,h,h',r,r',hd,hm,hm',?_,?_,?_,?_,?_,?_⟩
  · linear_combination one
  · linear_combination three
  · linear_combination four
  · linear_combination six
  · linear_combination nine
  linear_combination twelve

omit [IsAlgClosed K] in
theorem Relations.finish {x y t d h r : K} {f : ℕ → K} (g : Relations x y t β d h r f)
    (p : PoleRows b f) (hy : y ≠ 0) (ht : t ≠ 0) (hβ : β ≠ 0)
    (hd : d ≠ 0) : r-6*h+10 = 0 := by
  have hb : b*x = t^2*d*β := by
    apply mul_left_cancel₀ (show 2*y*t*β^4 ≠ 0 from
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hy) ht) (pow_ne_zero 4 hβ))
    linear_combination g.four - p.four - b*g.one
  have h₃ : f 3 = 2*x^3*y*t^2*β^4 := by linear_combination g.three+x^2*t*g.one
  have h₆ : f 6 = 6*x^2*y*d*t^4*β^5 := by linear_combination g.six+3*x^2*t*g.four
  have h₉ : f 9 = x*y*d^2*(8+h)*t^6*β^6 := by
    linear_combination g.nine+4*x^2*t*p.seven+4*x^2*t*b*g.four+8*x*y*d*t^4*β^5*hb
  have h₁₂ : f 12 = y*d^3*(12+r)*t^8*β^7 := by
    linear_combination g.twelve+6*x^2*t*p.ten+6*x^2*t*b*p.seven+6*x^2*t*b^2*g.four+
      12*y*d*t^4*β^5*(b*x+t^2*d*β)*hb
  have hh := p.next
  rw [h₁₂,h₉,h₆,h₃] at hh
  have hn : y*d^3*t^8*β^7 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hy (pow_ne_zero _ hd)) (pow_ne_zero _ ht)) (pow_ne_zero _ hβ)
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  linear_combination hh + (6*y*d^2*(8+h)*t^6*β^6
    -54*y*d*t^4*β^5*(b*x+t^2*d*β)
    +8*y*t^2*β^4*((b*x)^2+b*x*(t^2*d*β)+(t^2*d*β)^2))*hb

end Double

end J2.Seven360
