module

public import J2.FourteenB.Negative

/-! # The two surviving equations in the residue field -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}
variable {D : ℕ} {B T : ResidueField O}
variable {X Y Z H : O}

variable [CharP (ResidueField O) 5]

namespace Diagram
variable (h : Diagram s r D τ b l u v c)
include h

theorem slope (hb : Digit r 200 b B) : Digit r 200 (a₁ s.w) (2*B) := by
  have ht : Digit r 200 (65*s.w.coeff 1^2) 0 := Digit.deep (by decide : 200 < 2200)
    (deep_five _ le_rfl ⟨13*s.w.coeff 1^2,by ring⟩)
  have hh := (((h.two hb).mul_left (-81)).add ht).mul_left 7
  rw [map_ofNat red (n:=7),map_neg,map_ofNat red (n:=81),
    show (7:E)*(-81*(4*B)+0) = 2*B by linear_combination -454*B*five E] at hh
  exact hh

omit h in
theorem intercept (s : Setup O) (r : Gauge O 2200) : Digit r 400 (a₀ s.w) 0 := by
  apply Digit.deep (by decide : 400 < 440)
  exact dvd_mul_of_dvd_right (dvd_add
    (dvd_mul_of_dvd_right (s.third_level r (by decide : 440*5 = 2200)).dvd _)
    (deep_five r (by decide) ⟨13*s.w.coeff 1*s.w.coeff 2,by ring⟩)) _

theorem leading (hb : Digit r 200 b B) (he : Scaled r s.w X Y Z H) :
    -red Y+2*B*red X-B^3*red H = 0 ∧ red Z+2*B*red Y+B^4*red H = 0 := by
  obtain ⟨h₁,h₀⟩ := he.corrections (s.fourth_bound r (by decide))
  have dx := Digit.scale r 400 X
  have dy := Digit.scale r 600 Y
  have dz := Digit.scale r 800 Z
  constructor
  · have d₁ : Digit r 600 (2394*(r.π^800*Z)) 0 :=
      Digit.deep (by decide : 600 < 800) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have d₂ := dy.mul_left (1596*s.w.coeff 1)
    have d₃ := (h.slope hb).mul dx
    have d₄ := (((h.first hb).mul_right H).mul_left 114).congr (by decide : 600 < 840) h₁
    have hh := (((d₁.sub d₂).add d₃).add d₄).of_zero he.band.one
    simp only [map_mul,map_ofNat,h.one] at hh
    linear_combination hh+(319*red Y-23*B^3*red H)*five E
  · have d₁ := dz.mul_left (1596*s.w.coeff 1)
    have d₂ := ((h.two hb).mul_left 3192).mul dy
    have d₃ := (intercept s r).mul dx
    have d₄ := (((h.next hb).mul_right H).mul_left 228).congr (by decide : 800 < 840) h₀
    have hh := (((d₁.sub d₂).add d₃).add d₄).of_zero he.band.zero
    simp only [map_mul,map_ofNat,h.one] at hh
    linear_combination hh+(-319*red Z+2554*B*red Y-91*B^4*red H)*five E

end Diagram

theorem survive {L : Type*} [Field L] [CharP L 5] {B X Y Z H : L}
    (hb : B ≠ 0) (hs : X*Z = Y^2) (ha : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 ∨ H ≠ 0)
    (h₁ : -Y+2*B*X-B^3*H = 0) (h₀ : Z+2*B*Y+B^4*H = 0) :
    X ≠ 0 ∧ H ≠ 0 ∧ X ≠ B^2*H := by
  have hy : Y = 2*B*X-B^3*H := by linear_combination -h₁
  have hz : Z = -2*B*Y-B^4*H := by linear_combination h₀
  have he : 2*X^2 = B^4*H^2 := by
    rw [hz,hy] at hs
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination hs+(2*B^2*X^2-B^4*X*H)*five L
  have hh : H ≠ 0 := by
    intro h
    have h₂ : (2:L) ≠ 0 := by
      simpa using (show ((2:ℕ):L) ≠ 0 by rw [Ne,CharP.cast_eq_zero_iff L 5];decide)
    rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    have hx := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left h₂)
    simp [hx,h] at hy
    simp [hy,h] at hz
    exact ha.elim (· hx) (fun e => e.elim (· hy) (fun f => f.elim (· hz) (· h)))
  have hn := mul_ne_zero (pow_ne_zero 4 hb) (pow_ne_zero 2 hh)
  refine ⟨fun hx => hn (by rw [← he,hx];ring),hh,fun hx => hn ?_⟩
  rw [hx] at he
  linear_combination he

theorem Diagram.survive (h : Diagram s r D τ b l u v c) (hB : B ≠ 0)
    (hb : Digit r 200 b B) (he : Scaled r s.w X Y Z H) :
    red X ≠ 0 ∧ red H ≠ 0 ∧ red X ≠ B^2*red H :=
  FourteenB.survive hB he.square he.active (h.leading hb he).1 (h.leading hb he).2

end J2.FourteenB
