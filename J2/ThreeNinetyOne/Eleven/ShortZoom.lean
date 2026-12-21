module

public import J2.ThreeNinetyOne.Eleven.ShortVelocity
import J2.ThreeNinetyOne.Eleven.ThirteenDualZoom

/-! # Simultaneous scale for the inner radius and both parameters -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

/-- Weights 1,1,2 for the inverse inner radius, the velocity and the gap. -/
structure Zoom (O : ValuationSubring K) (δ v z ε : K) (B V Z : ResidueField O) : Prop where
  nz : ε ≠ 0
  small : Red O ε⁻¹ 0
  inner : Red O (ε*δ⁻¹) B
  vel : Red O (ε*v) V
  gap : Red O (ε^2*z) Z
  active : B = 0 → V = 0 → Z = 0 → False

theorem Stage.zoom [IsAlgClosed K] (y : Stage O f g h r t l w v z c e δ P Q H D) :
    ∃ ε B V Z, Zoom O δ v z ε B V Z := by
  let a : ℕ → K := fun i => if i = 0 then δ⁻¹ else if i = 1 then v else z
  let k : ℕ → ℕ := fun i => if i = 2 then 2 else 1
  have ha : ∀ i < 3, Red O (a i) 0 := by
    intro i hi
    interval_cases i
    · exact y.frame.small
    · exact y.vel
    exact y.gap
  obtain ⟨ε,x,hn,hs,hx,i,hi,hu⟩ := Thirteen.Dual.weigh a k ha
    (by intro i hi; dsimp [k]; split <;> decide)
    ⟨0,by decide,inv_ne_zero y.frame.nz⟩
  refine ⟨ε,x 0,x 1,x 2,hn,hs,?_,?_,hx 2 (by decide),?_⟩
  · simpa [a,k] using hx 0 (by decide)
  · simpa [a,k] using hx 1 (by decide)
  intro h₀ h₁ h₂
  interval_cases i <;> contradiction

namespace Zoom
variable (s : Zoom O δ v z ε B V Z)
include s

theorem root (hn : δ ≠ 0) (ht : RedPoly O (Good.dilate δ w) H) :
    RedPoly O (Good.dilate ε w) (Good.dilate B H) := by
  have he : Good.dilate (ε*δ⁻¹) (Good.dilate δ w) = Good.dilate ε w := by
    ext i
    rw [coeff_dilate,coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,
      mul_left_comm δ ε, mul_inv_cancel₀ hn,mul_one]
  exact he ▸ ht.dilate s.inner

theorem seven (fr : Frame O f g δ P Q D) (hi : i < 21) : Red O (ε^i*7) 0 := by
  have hx := ((s.inner.pow 21).mul fr.seven).mul (s.small.pow (21-i))
  rw [zero_pow (by omega : 21-i ≠ 0),mul_zero] at hx
  have hd := fr.nz
  have hn := s.nz
  convert hx using 1
  rw [mul_pow,inv_pow,inv_pow,show ε^21 = ε^i*ε^(21-i) by rw [← pow_add,Nat.add_sub_of_le hi.le]]
  field_simp

end Zoom

theorem tail_zero (hn : ε ≠ 0) (hs : Red O ε⁻¹ 0)
    (hd : Red O (d*ε⁻¹^n) A) (ha : Red O (ε^i*a) B) (hi : n < i) : Red O (d*a) 0 := by
  have hx := (hd.mul (hs.pow (i-n))).mul ha
  rw [zero_pow (by omega : i-n ≠ 0),mul_zero,zero_mul] at hx
  convert hx using 1
  rw [inv_pow,inv_pow,show ε^i = ε^n*ε^(i-n) by rw [← pow_add,Nat.add_sub_of_le hi.le]]
  field_simp

end Short

end J2.ThreeNinetyOne.Eleven
