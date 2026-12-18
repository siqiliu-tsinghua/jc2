module

public import J2.Five360.Series

/-! # Reading the two gaps into the fifth-power table -/

@[expose] public section
noncomputable section
namespace J2.Five360
open Polynomial
open scoped Classical

namespace Cert
open Check

variable {K : Type*} [Field K] {f : K[X]}

def point (f : K[X]) : ℕ → K
  | 2 => f.coeff 1
  | 3 => f.coeff 2
  | 5 => f.coeff 3
  | 7 => f.coeff 4
  | 11 => f.coeff 5
  | 13 => f.coeff 6
  | 17 => f.coeff 7
  | 19 => f.coeff 8
  | 23 => f.coeff 9
  | 29 => f.coeff 10
  | _ => 0

theorem value_label (hf : f.coeff 0 = 1) (hd : f.natDegree = 10) (j : ℕ) :
    value (point f) (label j) = f.coeff j := by
  match j with
  | 0 => rw [label,value_one,hf]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rw [label,value_prime _ (by decide)]; rfl
  | j+11 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

variable [CharP K 53] {g u : K[X]}

theorem solved (hd : f.natDegree = 10) (hh : Good.Segment 1 4 4 f u)
    (hs : Good.Segment 2 4 7 f (u^2)) (h₃ : u.coeff 3 = 0) (h₆ : (u^2).coeff 6 = 0) :
    ∀ i, Check.eval (point f) (base i) = f.coeff i := by
  have hv := value_label hh.f0 hd
  have hf := eval_jet hh (by decide) (by decide) (by decide) hv rfl unit_test 3 (by decide)
  have h₁ := eval_modZero (σ := point f) third
  rw [Check.eval_add,eval_times,value_one,hf,h₃,mul_zero,zero_add,Check.eval_add,Check.eval,
    Check.eval,add_zero] at h₁
  have ha : Check.eval (point f) (base 3) = f.coeff 3 := by
    rw [← hv 3]
    change Check.eval (point f) (base 3) = value (point f) 5
    push_cast at h₁
    linear_combination h₁
  have hm (j : ℕ) : Check.eval (point f) (middle j) = f.coeff j := by
    match j with
    | 3 => exact ha
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      rw [← hv]
      all_goals norm_num [middle,base,label,Check.eval]
    | j+11 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      rfl
  have he := eval_poly_jet hs (by decide) (by decide) (by decide) hm rfl half_test 6 (by decide)
  have h₂ := eval_modZero (σ := point f) sixth
  rw [Check.eval_add,eval_times,value_one,he,h₆,mul_zero,zero_add,Check.eval_add,Check.eval,
    Check.eval,add_zero] at h₂
  intro i
  by_cases hi : i = 6
  · subst i
    rw [← hv]
    change Check.eval (point f) (base 6) = value (point f) 13
    push_cast at h₂
    linear_combination h₂
  simpa only [middle,ite_eq_right hi] using hm i

theorem gaps (hf : f.natDegree = 10) (hg : g.natDegree = 12)
    (h : Good.Segment 5 4 22 f g) (hh : Good.Segment 1 4 4 f u)
    (hs : Good.Segment 2 4 7 f (u^2)) (h₃ : u.coeff 3 = 0) (h₆ : (u^2).coeff 6 = 0) :
    Zeroes (point f) constraints := by
  have hv := solved hf hh hs h₃ h₆
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  rw [List.mem_range'] at hi
  rw [eval_poly_jet h (by decide) (by decide) (by decide) hv rfl five_test i (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Cert

end J2.Five360
