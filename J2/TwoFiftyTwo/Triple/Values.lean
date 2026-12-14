module

public import J2.TwoFiftyTwo.Triple.Mother
public import J2.TwoFiftyTwo.Triple.Law
public import J2.Residue.TwoValues
public import J2.Poles.Angle

/-! # Single and paired nonvanishing for the triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Triple
open Polynomial Poles Residue TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] {P Q U W : Plane K}
    {f g M T : Polynomial K} {J z v a b : K}

def Amplitude (J a v : K) := 32*J+35*a^2*v^5 = 0 ∨ 32*J+210*a^2*v^5 = 0

theorem Amplitude.ne (h : Amplitude J a v) (hj : J ≠ 0) : v ≠ 0 := by
  intro he
  simp [Amplitude,he,hj] at h

private theorem mixed (he : a^2+b^2 = 10*a*b) (ha : a ≠ 0) (hb : b ≠ 0) :
    a^2+6*b^2 ≠ 0 := by
  intro h
  have hz : 625*a^2*b^2 = 0 := by
    linear_combination (6*a^2+b^2)*h-6*(a^2+b^2+10*a*b)*he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) (pow_ne_zero _ hb) hz

theorem Amplitude.incompatible (h : Amplitude J a v) (h' : Amplitude J b (-v))
    (hj : J ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (he : a^2+b^2 = 10*a*b) : False := by
  have hv := pow_ne_zero 5 (h.ne hj)
  have hz : a^2+b^2 ≠ 0 := he.trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
  rcases h with u|u <;> rcases h' with w|w
  · apply hz; apply mul_left_cancel₀ hv; linear_combination (u-w)/35
  · apply mixed he ha hb; apply mul_left_cancel₀ hv; linear_combination (u-w)/35
  · apply mixed (a := b) (b := a) (by linear_combination he) hb ha
    apply mul_left_cancel₀ hv
    linear_combination (u-w)/35
  apply hz
  apply mul_left_cancel₀ hv
  linear_combination (u-w)/210

variable [IsAlgClosed K]

theorem amplitude (h : Face 5 7 4 3 8 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hf : f = (X-C z)^3*g) (hv : Value (center z P) (center z Q) 15 200 9 v) :
    Amplitude J (g.eval z) v := by
  have hc := h.chart hz (by decide)
  obtain ⟨A,B,R,ht,hd,hr,hdiv⟩ := hc.contribution h.first h.second (h.centered z)
    (a := 9) (b := 7) (d := 1) (by decide +kernel) (by decide) rfl rfl (by decide)
    rfl (by decide) hf hv
  exact law (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using ht) h.jn hd hr hdiv

theorem single (h : Face 5 7 4 3 8 P Q f J) (hz : f.rootMultiplicity z = 3)
    (hs : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1)
    (hw : Piece P Q U W 40 200) (hb : border U = border P) : entry W 9 39 ≠ 0 := by
  have ho (t : K) : (border U).rootMultiplicity t = 5*f.rootMultiplicity t := by
    rw [hb,h.first,order_pow h.monic.ne_zero]
  have hv := hw.select (z := z) (k := 15) (by rw [ho,hz]) (by decide) (by decide)
    (i := 9) (by decide) h.source (by
      intro t ht _
      rw [ho]
      have := hs t ht
      norm_num
      omega)
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  exact (amplitude h hz hg hv).ne h.jn

theorem both (h : Face 5 7 4 3 8 P Q f J) (h₀ : f.rootMultiplicity 0 = 3)
    (h₁ : f.rootMultiplicity 1 = 3) (hs : ∀ t, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1)
    (hw : Piece P Q U W 40 200) (hb : border U = border P) : entry W 9 39 ≠ 0 := by
  intro he
  obtain ⟨v,hv,hu⟩ := hw.opposing (r := 5) (m := 8) (hb.trans h.first)
    h.monic h.degree h₀ h₁ zero_ne_one hs (by decide) (by decide) (by decide) (i := 9)
    (by decide) h.source (by decide) (by decide) he
  obtain ⟨M,hm⟩ := pair_factor h h₀ h₁ (d := 2) rfl
  have hl := amplitude h h₀ (g := (X-1)^3*M)
    (by rw [hm.factor,span,mul_pow,map_zero,sub_zero,mul_assoc]) hv
  have hr := amplitude h h₁ (g := X^3*M)
    (by rw [hm.factor,span,mul_pow,map_one,mul_comm (X^3),mul_assoc]) hu
  norm_num at hl hr
  have ha : Amplitude J (M.eval 0) v := by simpa [Amplitude] using hl
  exact ha.incompatible hr h.jn hm.left hm.right (constraint hm h hs)

end J2.TwoFiftyTwo.Triple
