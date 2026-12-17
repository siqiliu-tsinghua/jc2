module

public import J2.TripleSeven.Angle

/-! # The degree seven and degree three equations and the exceptional even face -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven

variable {K : Type*} [Field K] [CharZero K] {a b z u v w l m n J : K}

theorem Seven.active (g : Seven a b z u v w l m J) (hj : J ≠ 0) : a ≠ 0 := by
  rintro rfl
  obtain ⟨e₁,e₂,e₃,e₄,e₅,_,e₇,e₈⟩ := g
  have h₁ : u = 0 := by linear_combination e₁/14
  subst u
  have h₂ : v = 12*b/7 := by linear_combination e₂/28
  subst v
  have h₃ : w = 12*z/7 := by linear_combination e₃/42
  subst w
  have h₄ : l = 30*b^2/49 := by linear_combination e₄/56
  subst l
  have h₅ : m = 60*b*z/49 := by linear_combination e₅/70
  subst m
  have h₆ : b^2*z = 0 := by linear_combination 7*e₇/120
  apply hj
  rcases mul_eq_zero.mp h₆ with hb|hz
  · have := eq_zero_of_pow_eq_zero hb
    simp [this] at e₈
    exact e₈.symm
  · simp [hz] at e₈
    exact e₈.symm

def septic (b : K) :=
  3026520525*b^7-7638361325*b^6+8153075700*b^5-4780667115*b^4+
    1665441645*b^3-345083382*b^2+39414816*b-1915992

def slope (b : K) := -252105*b^2+180075*b-30870

def intercept (b : K) := 84035*b^3-77175*b^2+22932*b-2208

def cubic (b : K) := 8750*b^3-5250*b^2+1155*b-88

theorem Seven.eliminate (g : Seven 1 b z u v w l m J) :
    septic b = 0 ∧ slope b*z+intercept b = 0 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,_⟩ := g
  have h₁ : u = 12/7 := by linear_combination e₁/14
  subst u
  have h₂ : v = 12*b/7+30/49 := by linear_combination e₂/28
  subst v
  have h₃ : w = 60*b/49+12*z/7-20/343 := by linear_combination e₃/42
  subst w
  have h₄ : l = 30*b^2/49-60*b/343+60*z/49+45/2401 := by linear_combination e₄/56
  subst l
  have h₅ : m = -60*b^2/343+60*b*z/49+180*b/2401-60*z/343-144/16807 := by
    linear_combination e₅/70
  subst m
  have f : 36015*z^2+(4410-20580*b)*z-3430*b^3+6615*b^2-2520*b+276 = 0 := by
    linear_combination -16807*e₆/24
  have t : slope b*z+intercept b = 0 := by
    unfold slope intercept
    linear_combination -16807*21*e₇/24 - 8*f
  refine ⟨?_,t⟩
  have hh : -72030*septic b = 0 := by
    unfold septic slope intercept at *
    linear_combination (-252105*b^2+180075*b-30870)^2*f -
      (36015*((-252105*b^2+180075*b-30870)*z-(84035*b^3-77175*b^2+22932*b-2208))+
       (4410-20580*b)*(-252105*b^2+180075*b-30870))*t
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem Five.eliminate (g : Five 1 b u v w l m n J) : cubic b = 0 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,_⟩ := g
  have h₁ : u = 14/5 := by linear_combination e₁/10
  subst u
  have h₂ : v = 14*b/5+63/25 := by linear_combination e₂/20
  subst v
  have h₃ : w = 126*b/25+84/125 := by linear_combination e₃/30
  subst w
  have h₄ : l = 63*b^2/25+252*b/125-21/625 := by linear_combination e₄/40
  subst l
  have h₅ : m = 252*b^2/125-84*b/625+126/15625 := by linear_combination e₅/50
  subst m
  have h₆ : n = 84*b^3/125-126*b^2/625+126*b/3125-231/78125 := by
    linear_combination e₆/60
  subst n
  unfold cubic
  linear_combination 78125*e₇/84

theorem Five.even (g : Five 0 5 u v w l m n J) :
    u = 0 ∧ v = 14 ∧ w = 0 ∧ l = 63 ∧ m = 0 ∧ n = 84 ∧ J = -1680 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,_,e₈⟩ := g
  have h₁ : u = 0 := by linear_combination e₁/10
  subst u
  have h₂ : v = 14 := by linear_combination e₂/20
  subst v
  have h₃ : w = 0 := by linear_combination e₃/30
  subst w
  have h₄ : l = 63 := by linear_combination e₄/40
  subst l
  have h₅ : m = 0 := by linear_combination e₅/50
  subst m
  have h₆ : n = 84 := by linear_combination e₆/60
  subst n
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by linear_combination e₈⟩

end J2.TripleSeven
