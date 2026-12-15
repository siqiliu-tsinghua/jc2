module

public import J2.GD.Jet.Quadratic

/-! # Eliminating the last five equations of a terminal sextuple of ratio five to six -/

@[expose] public section
noncomputable section
namespace J2.Six56
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {a b c d h x y z : K}
    {A B R f g : K[X]} {u L : K}

/-- The two homogeneous resultants have only the common direction b = 0. -/
theorem common
    (hp : 60*a^2*b^2-120*a*b^3+16*a*h+75*b^4-32*b*h = 0)
    (hq : 60*a^3*b^2-120*a^2*b^3+8*a^2*h+90*a*b^4-8*a*b*h-15*b^5-16*b^2*h = 0)
    (hr : 2100*a^4*b^2-4200*a^3*b^3+40*a^3*h+4050*a^2*b^4+440*a^2*b*h-
      1875*a*b^5-1280*a*b^2*h+450*b^6+480*b^3*h+56*h^2 = 0) : h = 0 := by
  have hr₁ : 15*b^2*(a-b)*(4*a^2-8*a*b+7*b^2)/2 = 0 := by
    linear_combination hq - (a+b)*hp/2
  have hr₂ : 600*b^2*(832*a^6-5824*a^5*b+17344*a^4*b^2-28720*a^3*b^3+
      28072*a^2*b^4-14800*a*b^5+3213*b^6) = 0 := by
    linear_combination (16*(a-2*b))^2*hr -
      (56*(16*(a-2*b)*h-(60*a^2*b^2-120*a*b^3+75*b^4))+
        16*(a-2*b)*(40*a^3+440*a^2*b-1280*a*b^2+480*b^3))*hp
  have hb : b^10 = 0 := by
    linear_combination
      (-128*a^5/405+1844*a^4*b/945-183068*a^3*b^2/36855+27511*a^2*b^3/4095-
        179222*a*b^4/36855+7223*b^5/5460)*hr₁+
      (a^2/52650-487*a*b/11793600+431*b^2/11793600)*hr₂
  have : b = 0 := eq_zero_of_pow_eq_zero hb
  subst b
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination hr/56-5*a^2*hp/112

/-- The first two equations solve for c and d without an extra
nonvanishing condition. -/
theorem reduced
    (h₁ : 10*a^2-8*a*b+b^2+2*c = 0)
    (h₂ : 400*a^3-230*a^2*b-5*a*b^2-10*a*c+45*b*c+45*d-6*h = 0)
    (h₃ : 325*a^4-170*a^3*b-5*a*b*c-5*a*d+34*a*h+50*b*d-20*b*h+25*c^2 = 0)
    (h₄ : 10*a^5-5*a^4*b+2*a*b*h-b^2*h+5*c*d = 0)
    (h₅ : 10*a^6-5*a^5*b+5*a*c*d+10*a*c*h-5*b*c*h+30*d^2+3*d*h = 0) :
    h = 0 := by
  have hc : c = -5*a^2+4*a*b-b^2/2 := by linear_combination h₁/2
  subst c
  have hd : d = -10*a^3+11*a^2*b-4*a*b^2+b^3/2+2*h/15 := by linear_combination h₂/45
  subst d
  apply common (a := a) (b := b-2*a)
  · linear_combination 12*h₃/5
  · linear_combination 12*h₄
  · linear_combination 60*h₅

theorem eliminate
    (h₁ : 10*a^2*h^2-8*a*h*x+x^2+2*h*y = 0)
    (h₂ : 400*a^3*h^2-230*a^2*h*x-5*a*x^2-10*a*h*y+45*x*y+45*h*z-6*h^3 = 0)
    (h₃ : 325*a^4*h^2-170*a^3*h*x-5*a*x*y-5*a*h*z+34*a*h^3+50*x*z-20*x*h^2+25*y^2 = 0)
    (h₄ : 10*a^5*h^2-5*a^4*h*x+2*a*x*h^2-x^2*h+5*y*z = 0)
    (h₅ : 10*a^6*h^2-5*a^5*h*x+5*a*y*z+10*a*y*h^2-5*x*y*h+30*z^2+3*z*h^2 = 0) :
    z = 0 := by
  by_cases hn : h = 0
  · subst h
    have hx : x = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination h₁
    subst x
    have hy : y = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination h₃/25
    subst y
    apply eq_zero_of_pow_eq_zero (n := 2)
    linear_combination h₅/30
  obtain ⟨b,rfl⟩ := (show h ∣ x from (isUnit_iff_ne_zero.mpr hn).dvd)
  obtain ⟨c,rfl⟩ := (show h ∣ y from (isUnit_iff_ne_zero.mpr hn).dvd)
  obtain ⟨d,rfl⟩ := (show h ∣ z from (isUnit_iff_ne_zero.mpr hn).dvd)
  exfalso
  apply hn
  apply reduced (a := a) (b := b) (c := c) (d := d) <;>
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination h₄
  · linear_combination h₅

end J2.Six56
