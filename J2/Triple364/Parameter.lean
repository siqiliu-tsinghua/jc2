module

public import J2.Triple364.Angle
public import J2.Check.HornerPair

/-! # An exact quintic parameter for the first row -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

open Check.Horner

def modulus : List ℤ := [1066,-16950,107000,-334375,515625,-312500]

def left : ℕ → List ℤ
  | 2 => [-1430,17900,-83125,168750,-125000]
  | 3 => [0,125]
  | 4 | 5 => [125]
  | _ => []

def right : ℕ → List ℤ
  | 3 => [-798,10003,-46515,94500,-70000]
  | 4 => [-2009,25130,-116375,236250,-175000]
  | 5 => [35,175]
  | 6 => [175]
  | 7 => [125]
  | _ => []

variable [CharZero K] {a b c p q r s : K}

theorem Angle.normalize (h : Angle a b c p q r s) :
    Angle 1 (b/a^2) (c/a^3) (p/a) (q/a^2) (r/a^3) (s/a^4) := by
  have ha := h.first
  refine ⟨?_,?_,?_,?_,?_,?_,div_ne_zero h.last (pow_ne_zero _ ha)⟩
  · field_simp; linear_combination h.h1
  · field_simp; linear_combination h.h2
  · field_simp; linear_combination h.h3
  · field_simp; linear_combination h.h4
  · field_simp; linear_combination h.h5
  · field_simp; linear_combination h.h6

theorem solve (h : Angle 1 b c p q r s) :
    val b modulus = 0 ∧ 125*c = val b (left 2) ∧ 125*p = val b (right 6) ∧
      125*q = val b (right 5) ∧ 125*r = val b (right 4) ∧ 125*s = val b (right 3) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := h
  have hp : p = 7/5 := by linear_combination -h1/5
  subst p
  have hq : q = 7*b/5+7/25 := by linear_combination -h2/10
  subst q
  have hr : r = 14*b/25 + 7*c/5 - 7/125 := by linear_combination -h3/15
  subst r
  have hs : s = 7*b^2/25 - 21*b/125 + 14*c/25 + 14/625 := by linear_combination -h4/20
  subst s
  have hh : val b modulus = 0 := by
    norm_num [val,modulus]
    linear_combination 1953125/2058*((14*b-21/5)^2*h6-
      ((14*b-21/5)*(-42/125)+(42/5)*((14*b-21/5)*c+21*b^2/5-56*b/25+182/625))*h5)
  refine ⟨hh,?_⟩
  norm_num [val,modulus,left,right] at hh ⊢
  have hd : c = -1000*b^4+1350*b^3-665*b^2+716*b/5-286/25 := by
    linear_combination (2500000*b^4/7-3375000*b^3/7+237500*b^2-357250*b/7+28425/7)*h5+
      (16*c+28/25-24*b/5)*hh
  rw [hd]
  repeat' apply And.intro
  all_goals ring

end J2.Triple364
