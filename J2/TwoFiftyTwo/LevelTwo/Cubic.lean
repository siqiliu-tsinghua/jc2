module

public import J2.GD.Jet.CubicPosition

/-! # The signed product over three orbits of simple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.LevelTwo

variable {K : Type*} [Field K] [CharZero K] {a b c x y z : K}

def equation (t : K) := 36*t^3+36*t^2+15*t+2 = 0
def slope (t : K) := -54*t^2-45*t-9
def amplitude (t : K) := -28*t^2-64*t/3-59/9
def minimal (u : K) := 729*u^3+2187*u^2-216*u+8 = 0

theorem read_amplitude (ha : equation a) (hx : x^2*slope a^3 = 9) :
    x^2 = amplitude a := by
  have hn : slope a^3 ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  apply mul_right_cancel₀ hn
  rw [hx]
  unfold equation at ha
  unfold amplitude slope
  linear_combination -(122472*a^5+277020*a^4+250290*a^3+113157*a^2+25731*a+2385)*ha

theorem spectrum (ha : equation a) : minimal (amplitude a) := by
  unfold equation at ha
  unfold minimal amplitude
  linear_combination -(444528*a^3+571536*a^2+281988*a+54984)*ha

theorem recover (ha : equation a) : 68*a = 189*amplitude a^2+573*amplitude a-54 := by
  unfold equation at ha
  unfold amplitude
  linear_combination -(4116*a+2156)*ha

theorem separate (ha : equation a) (hb : equation b) (hn : a ≠ b) : amplitude a ≠ amplitude b := by
  intro h
  have hh := recover ha
  rw [h,← recover hb] at hh
  exact hn (mul_left_cancel₀ (by norm_num : (68:K) ≠ 0) hh)

theorem difference (ha : minimal a) (hb : minimal b) (hn : a ≠ b) :
    a^2+a*b+b^2+3*(a+b)-8/27 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  unfold minimal at ha hb
  linear_combination (ha-hb)/729

theorem symmetric (ha : minimal a) (hb : minimal b) (hc : minimal c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a+b+c = -3 ∧ a*b+b*c+c*a = -8/27 ∧ a*b*c = -8/729 := by
  have h₁ := difference ha hb hab
  have h₂ := difference ha hc hac
  have he : a+b+c = -3 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc)
    linear_combination h₁-h₂
  have hf : a*b+b*c+c*a = -8/27 := by linear_combination (a+b)*he-h₁
  refine ⟨he,hf,?_⟩
  unfold minimal at ha
  linear_combination ha/729+a*hf-a^2*he

/-- All signs are retained. The product over the possible signed sums
has value 71936/243, so none of the sums vanishes. -/
theorem signed (ha : equation a) (hb : equation b) (hc : equation c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x^2*slope a^3 = 9) (hy : y^2*slope b^3 = 9) (hz : z^2*slope c^3 = 9) :
    1+x+y+z ≠ 0 := by
  have ht := symmetric (spectrum ha) (spectrum hb) (spectrum hc)
    (separate ha hb hab) (separate ha hc hac) (separate hb hc hbc)
  rw [← read_amplitude ha hx,← read_amplitude hb hy,← read_amplitude hc hz] at ht
  obtain ⟨h₁,h₂,h₃⟩ := ht
  intro he
  have hd : ((1+(x^2+y^2+z^2))^2-4*((x^2+y^2+z^2)+(x^2*y^2+y^2*z^2+z^2*x^2)))^2 =
      64*(x^2*y^2*z^2) := by
    have h : (1+(x^2+y^2+z^2))^2-4*((x^2+y^2+z^2)+(x^2*y^2+y^2*z^2+z^2*x^2)) =
        -8*x*y*z := by
      rw [show z = -(1+x+y) by linear_combination he]
      ring
    rw [h]
    ring
  rw [h₁,h₂,h₃] at hd
  norm_num at hd

end J2.TwoFiftyTwo.LevelTwo
