module

public import J2.Twenty345.Twins.High

/-! # A nonzero remainder contradicts the last five rows -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {H P : Polynomial F} {a b c d e f r : F} {p : ℕ → F}

theorem final_rows (hr : r ≠ 0)
    (h₄ : c^3-c*d^2-2*c*d = 0)
    (h₂ : -2*c^3*d-2*c^3-2*c*d^2+2*c*d+2*c = 0)
    (h₁ : -2*c^4+2*c^2*d-d^2+d+1 = 0)
    (h₀ : 2*c^3-2*c*d+c = r) : False := by
  have hd : (d-2)*r = 0 := by grind only
  have hd' := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hr)
  subst d
  have hc : c ≠ 0 := by grind only
  have he : c^2 = 3 := by
    apply mul_left_cancel₀ hc
    grind only
  grind only

theorem Values.low (h : Values 0 2 c d c (-1) r p) : False := by
  have h₉ := h.r15
  have h₈ := h.r14
  have h₇ := h.r13
  have h₆ := h.r12
  have h₅ := h.r11
  have h₄ := h.gap
  have h₃ := h.r9
  have h₂ := h.r8
  have h₁ := h.r7
  have h₀ := h.r6
  have k₉ : p 9 = 1 := by grind only
  have k₈ : p 8 = 0 := by grind only
  have k₇ : p 7 = 1 := by grind only
  have k₆ : p 6 = 2*c := by grind only
  have k₅ : p 5 = d-2 := by grind only
  rw [k₉,k₈,k₇,k₆,k₅] at h₃
  rw [k₈,k₇,k₆,k₅,h₄] at h₂
  rw [k₇,k₆,k₅,h₄] at h₁
  have k₃ : p 3 = -2*c^2+2*d := by grind only
  have k₂ : p 2 = 2*c*d+c := by grind only
  rw [k₃] at h₁
  have k₁ : p 1 = 2*c^2-d^2-2*d+1 := by grind only
  rw [k₂,k₃,h₄,k₅,k₆] at h₀
  have k₀ : p 0 = 2*c^3-2*c*d+2*c := by grind only
  have ha := h.r4
  have hb := h.r2
  have hc := h.r1
  have hd := h.r0
  rw [k₀,k₁,k₂,k₃,h₄] at ha
  rw [k₀,k₁,k₂] at hb
  rw [k₀,k₁] at hc
  rw [k₀] at hd
  have hr := h.nz
  clear * - ha hb hc hd hr
  exact final_rows (c := c) (d := d) hr (by grind only) (by grind only)
    (by grind only) (by grind only)

theorem Values.false (h : Values a b c d e f r p) : False := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h.high
  exact h.low

theorem Six.false {z w : F} (h : Six H z w) : False := by
  obtain ⟨G,hG⟩ := h.move
  obtain ⟨_,_,hh⟩ := hG.values
  exact hh.false

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

theorem impossible (h : Halves s x m u B) : False := by
  obtain ⟨_,_,g⟩ := grid h
  exact (g.six h).false

end J2.Twenty345.Twins
