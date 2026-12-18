module

public import J2.Seven360.Fourth.Shape

/-! # Symmetry forced by the two endpoint equations -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


variable [CharZero K] {f₀ g₀ h r h' r' o e y₀ t : K} {σ τ : ℕ → K}

theorem Sample.scale (x : Sample M A N H L z ε J d σ) :
    N.eval z ≠ 0 ∧ A.eval z ≠ 0 ∧
    A.eval z*H.eval z = N.eval z^2*ratio6 σ ∧
    A.eval z^2*L.eval z = N.eval z^3*ratio7 σ := by
  have hn : Check.value σ 257 ≠ 0 := x.frame.fourth
  rw [x.base,x.fifth,x.sixth,x.seventh,ratio6,ratio7]
  have hm := x.unit
  have hd := x.dn
  refine ⟨by simp [hn,hm,hd],by simp [hn,hm,hd],?_,?_⟩ <;> field_simp

omit [CharZero K] in
theorem angle_same (hn : f₀*z+g₀ ≠ 0) (hm : -f₀*z+g₀ ≠ 0)
    (hx : a*(z*o+e) = (f₀*z+g₀)^2*h) (hy : a*(-z*o+e) = (-f₀*z+g₀)^2*h')
    (he : (z^2*f₀^2+g₀^2)*o = 2*f₀*g₀*e) : h = h' := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hn) (pow_ne_zero 2 hm))
  linear_combination (f₀*z+g₀)^2*hy - (-f₀*z+g₀)^2*hx + 2*z*a*he

theorem angle_center (hn : f₀*z+g₀ ≠ 0) (hm : -f₀*z+g₀ ≠ 0)
    (hz : z ≠ 0) (hf : f₀ ≠ 0) (hr : r ≠ h^2)
    (hx : a*(z*o+e) = (f₀*z+g₀)^2*h) (hy : a*(-z*o+e) = (-f₀*z+g₀)^2*h)
    (ha : a^2*(z*y₀+t) = (f₀*z+g₀)^3*r) (hb : a^2*(-z*y₀+t) = (-f₀*z+g₀)^3*r)
    (he : f₀^2*t-f₀*e*o-g₀*(f₀*y₀-o^2) = 0) : g₀ = 0 := by
  have ho : a*o = 2*g₀*f₀*h := by
    apply mul_left_cancel₀ hz
    linear_combination hx/2-hy/2
  have hv : a*e = (g₀^2+(f₀*z)^2)*h := by linear_combination hx/2+hy/2
  have hy' : a^2*y₀ = f₀*(3*g₀^2+(f₀*z)^2)*r := by
    apply mul_left_cancel₀ hz
    linear_combination ha/2-hb/2
  have ht : a^2*t = g₀*(g₀^2+3*(f₀*z)^2)*r := by linear_combination ha/2+hb/2
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hf) (mul_ne_zero hn hm))
    (sub_ne_zero.mpr hr))
  linear_combination (-1/2)*a^2*he + (f₀^2/2)*ht - (g₀*f₀/2)*hy' - (f₀*a*o/2)*hv +
    ((g₀*(a*o+2*g₀*f₀*h)-f₀*(g₀^2+(f₀*z)^2)*h)/2)*ho

end Fourth

end J2.Seven360
