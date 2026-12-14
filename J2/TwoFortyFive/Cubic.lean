module

public import J2.TwoFortyFive.Reduced
public import J2.GD.Triples.Rows

/-! # Four high clock rows for three double roots with one simple root -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive.Triple
open Polynomial

open GD.Triples
variable {K : Type*} [Field K] {a b c d e p : K} {G : Polynomial K}

def quad (d e : K) : Polynomial K := X^2+C d*X+C e

theorem expand (a b c p d e : K) :
    reducedClock (cubic a b c) X (C p*quad d e) =
    C p*(C (7*d-5*a)*X^4 + C (14*e+2*a*d-10*b)*X^3 +
      C (9*a*e-3*b*d-15*c)*X^2 + C (4*b*e-8*c*d)*X + C (-c*e)) := by
  simp only [reducedClock,quad,cubic,derivative_mul,map_add,derivative_C,derivative_X,
    derivative_pow,map_sub,map_neg,map_mul,map_ofNat,map_natCast]
  norm_num
  ring

theorem normalize (hd : G.natDegree = 2) : ∃ p d e : K, p ≠ 0 ∧ G = C p*quad d e := by
  have hp : G.coeff 2 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd)
  refine ⟨_,G.coeff 1/G.coeff 2,G.coeff 0/G.coeff 2,hp,?_⟩
  conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
  rw [hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,quad,mul_add,← mul_assoc,
    ← map_mul,mul_div_cancel₀ _ hp]
  ring

theorem rows (hp : p ≠ 0) (h : reducedClock (cubic a b c) X (C p*quad d e) = 1) :
    7*d-5*a = 0 ∧ 14*e+2*a*d-10*b = 0 ∧ 9*a*e-3*b*d-15*c = 0 ∧
    4*b*e-8*c*d = 0 ∧ c ≠ 0 := by
  rw [expand] at h
  have ht (k : ℕ) := congrArg (fun f : Polynomial K => f.coeff k) h
  have h₀ := congrArg (eval (0:K)) h
  have h₁ := ht 1
  have h₂ := ht 2
  have h₃ := ht 3
  have h₄ := ht 4
  simp only [coeff_C_mul,coeff_add,coeff_C,coeff_X_pow,coeff_X,coeff_one] at h₁ h₂ h₃ h₄
  norm_num [hp] at h₁ h₂ h₃ h₄
  refine ⟨h₄,h₃,h₂,h₁,?_⟩

  rintro rfl
  simp at h₀

/-- After dilation the two cubics have coefficient triples (7,14,7) and (7,21,21). -/
theorem shapes [CharZero K] (hd : G.natDegree = 2) (h : reducedClock (cubic a b c) X G = 1) :
    ∃ t r : K, t ≠ 0 ∧ (r = 14 ∨ r = 21) ∧ a = 7*t ∧ b = r*t^2 ∧ c = (2*r-21)*t^3 := by
  obtain ⟨p,d,e,hp,rfl⟩ := normalize hd
  obtain ⟨h₁,h₂,h₃,h₄,hc⟩ := rows hp h
  obtain ⟨t,ht⟩ : ∃ t : K, a = 7*t := ⟨a/7,by ring⟩
  subst a
  have hd : d = 5*t := by linear_combination h₁/7
  subst d
  have he : e = 5*b/7-5*t^2 := by linear_combination h₂/14
  subst e
  have h' : c = 2*b*t-21*t^3 := by linear_combination -h₃/15
  subst c
  have hn : t ≠ 0 := by rintro rfl; simp at hc
  have hb : (b-14*t^2)*(b-21*t^2) = 0 := by linear_combination 7*h₄/20
  rcases mul_eq_zero.mp hb with hb|hb
  · rw [sub_eq_zero.mp hb]
    exact ⟨t,14,hn,.inl rfl,rfl,rfl,by ring⟩
  rw [sub_eq_zero.mp hb]
  exact ⟨t,21,hn,.inr rfl,rfl,rfl,by ring⟩

end J2.TwoFortyFive.Triple
