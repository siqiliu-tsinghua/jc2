module

public import J2.TwinCubic.Eliminate

/-! # Opposite angles and the six rows of the normalized clock -/

@[expose] public section
noncomputable section
namespace J2.TwinCubic
open Polynomial Poles

variable {K : Type*} [Field K] [CharZero K]
    {a b c d e p q r s t u v w z x y J : K}

theorem angular (hj : J ≠ 0) (hp : TripleLaw J p r)
    (hq : TripleLaw J (z*p) (-r)) (h : z*w = -1) :
    z-w = 0 ∨ (z-w)^2+8 = 0 := by
  have hz : z ≠ 0 := left_ne_zero_of_mul (h.trans_ne (by simp))
  let A := p^2*r^5
  change 3*J^2+60*J*A+100*A^2 = 0 at hp
  have hA : A ≠ 0 := by intro he; simp [he,hj] at hp
  have hb : 3*J^2-60*J*(z^2*A)+100*(z^2*A)^2 = 0 := by
    dsimp [A]
    unfold TripleLaw at hq
    linear_combination hq
  by_cases hh : z^2+1 = 0
  · left
    apply mul_left_cancel₀ hz
    linear_combination hh-h
  right
  have hc : 3*J-5*(z^2-1)*A = 0 := by
    apply mul_left_cancel₀ (show 20*A*(z^2+1) ≠ 0 by simp [hh,hA])
    linear_combination hp-hb
  have hd : z^4+10*z^2+1 = 0 := by
    apply mul_left_cancel₀ (show 25*A^2 ≠ 0 by simp [hA])
    linear_combination 3*hp-(3*J+5*(z^2-1)*A+60*A)*hc
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination hd+(z*w-1-2*z^2)*h

def L (a : K) := -15-7*a/3

theorem symmetric (hc : z-w = 0 ∨ (z-w)^2+8 = 0) (hw : z*w = -1)
    (hf : 13*z*e+5*a*L a-3*w*L e = 225)
    (hg : 3*z*L a+5*e*L e-13*a*w = 225)
    (hh : 12*(z-w)+4*z*e*L a-4*a*w*L e = -300) : False := by
  unfold L at hf hg hh
  apply incompatible (s := a+e) (t := a-e) (d := z+w) hc
  · linear_combination 4*hw
  · linear_combination 6*hf+6*hg
  · linear_combination 3*hf-3*hg
  · linear_combination 3*hh

theorem rows (hj : J ≠ 0) (hp : TripleLaw J p r) (hq : TripleLaw J (z*p) (-r))
    (h₁ : 14*a+6*u = -90)
    (h₂ : 13*b+5*a*u-3*v = 225)
    (h₃ : 12*z+4*b*u-4*a*v-12*w = -300)
    (h₄ : 3*z*u-5*b*v-13*a*w = 225)
    (h₅ : -6*z*v-14*b*w = -90)
    (h₆ : z*w = -1) : False := by
  have hu : u = L a := by unfold L; linear_combination h₁/6
  let e := -b*w
  have he : b = z*e := by dsimp [e]; linear_combination b*h₆
  have hv : v = w*L e := by
    unfold L
    dsimp [e]
    linear_combination w*h₅/6+v*h₆
  rw [hu,he,hv] at h₂ h₃ h₄
  apply symmetric (a := a) (e := e) (angular hj hp hq h₆) h₆
  · linear_combination h₂
  · linear_combination h₄+5*e*L e*h₆
  · linear_combination h₃

end J2.TwinCubic
