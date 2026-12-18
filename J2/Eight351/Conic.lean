module

public import J2.Eight351.Sound
public import J2.TripleClock.Conic

/-! # Choosing the parameter on the reduced conic -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}


variable [CharP K 19] {i l r s v t y u a : K}

theorem nineteen : (19:K) = 0 := by simpa using CharP.cast_eq_zero K 19

theorem label_values (h : label i) : i = 8 ∨ i = 12 := by
  have he : (i-8)*(i-12) = 0 := by
    unfold label at h
    linear_combination h - 13 * nineteen (K := K)
  simpa [sub_eq_zero] using he

theorem label_ne (h : label i) : i ≠ 0 := by
  have hz : (19:K) = 0 := nineteen
  rcases label_values h with rfl|rfl <;> grind

theorem labels (h : label i) (h' : label l) :
    ∃ j : ℕ, (j = 1 ∨ j = 7 ∨ j = 8) ∧ (j:K) ≠ 0 ∧ -i/l = -(j:K)^2 := by
  have hl := label_ne h'
  have hz : (19:K) = 0 := nineteen
  rcases label_values h with rfl | rfl <;> rcases label_values h' with rfl | rfl
  · refine ⟨1,by simp,by simp,?_⟩
    rw [div_eq_iff hl]; push_cast; grind
  · refine ⟨8,by simp,?_,?_⟩
    · push_cast; grind
    rw [div_eq_iff hl]; push_cast; grind
  · refine ⟨7,by simp,?_,?_⟩
    · push_cast; grind
    rw [div_eq_iff hl]; push_cast; grind
  refine ⟨1,by simp,by simp,?_⟩
  rw [div_eq_iff hl]; push_cast; grind

theorem ratios (h : Match z w i l M) (hn : Regular z w M) :
    ∃ r s : K, Ratios z w (-i/l) r s M := by
  obtain ⟨hz,hw,hd,hv,hu⟩ := hn
  have hk := label_ne h.first
  have hl := label_ne h.other
  have he : z^3*(M.eval z)^2 = -w^3*(M.eval w)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero hk (pow_ne_zero 3 hd))
    linear_combination h.pair
  let r := -(z*M.eval z)/(w*M.eval w)
  have hr : r^2*z = -w := by
    unfold r
    field_simp
    linear_combination he
  have hr' : M.eval z = r^3*M.eval w := by
    apply mul_left_cancel₀ hz
    have h₁ : r*(w*M.eval w) = -(z*M.eval z) := div_mul_cancel₀ _ (mul_ne_zero hw hv)
    linear_combination h₁ - r*M.eval w*hr
  have hd' : (1+r^2)*z = z-w := by linear_combination hr
  have ha := left_ne_zero_of_mul (hd'.trans_ne hd)
  let s := M.eval 0/((1+r^2)*M.eval w)
  have hs : M.eval 0 = s*(1+r^2)*M.eval w := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ _ (mul_ne_zero ha hv)).symm
  have hn : r ≠ 0 := fun h₀ => hw (by simpa [h₀] using hr.symm)
  refine ⟨r,s,hr,hr',hs,?_,ha,hn,div_ne_zero hu (mul_ne_zero ha hv)⟩
  have hx := h.third
  rw [show w-z = -((1+r^2)*z) by rw [hd']; ring,hs] at hx
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero hz hw))
    (pow_ne_zero 2 (mul_ne_zero ha hv)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff hl]
  linear_combination -hx

theorem param (hc : v^2 = -(1+r^2)) (hd : 1-r-6*v ≠ 0) :
    ∃ t y, y ≠ 0 ∧ y = 1+t*t ∧ r*y = 1-t*t-12*t ∧ v*y = 6-6*t*t+2*t := by
  have h₀ : (19:K) = 0 := nineteen
  have h₂ : (2:K) ≠ 0 := by grind
  refine ⟨(6*r-v)/(1-r-6*v),2/(1-r-6*v),div_ne_zero h₂ hd,?_,?_,?_⟩
  · field_simp
    linear_combination -37*hc + 2*h₀
  · field_simp
    linear_combination 37*hc + (-2+4*r-24*r*v-4*r^2)*h₀
  · let a := (6*r-v)/(1-r-6*v)
    have hn : a*(1-r-6*v) = 6*r-v := div_mul_cancel₀ _ hd
    have hy : 2/(1-r-6*v)*(1-r-6*v) = 2 := div_mul_cancel₀ _ hd
    change _ = 6-6*a*a+2*a
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    linear_combination v*(1-r-6*v)*hy + (6*(a*(1-r-6*v)+(6*r-v))-2*(1-r-6*v))*hn +
      222*hc + (-12-4*v*r-24*v^2+4*v)*h₀

end Cert

end J2.Eight351
