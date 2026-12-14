module

public import J2.TwoFortyFive.PairClock

/-! # A quartic for the two light endpoint values -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial TwoRoots

variable {K : Type*} [Field K] [CharZero K] {a b c z t A B : K} {M G : Polynomial K}

def quartic (r : K) := r^4+10*r^3+20*r^2+10*r+1

theorem ratio (h₀ : t*(5*a*A) = 1) (h₁ : t*(4*b*A-2*a*B) = -4)
    (h₂ : t*(3*c*A-3*b*B) = 6) (h₃ : t*(2*z*A-4*c*B) = -4)
    (h₄ : t*(-5*z*B) = 1) :
    ∃ r : K, z = r*a ∧ quartic r = 0 := by
  let r := 5*t*A*z
  have hr : r*B = -A := by unfold r; linear_combination -A*h₄
  have he : z = r*a := by unfold r; linear_combination -z*h₀
  refine ⟨r,he,?_⟩
  have hu : 5*t*A*z = r := rfl
  have e₁ : 4*r*t*b*A+2*t*a*A = -4*r := by
    linear_combination r*h₁+2*t*a*hr
  have e₂ : 3*r*t*c*A+3*t*b*A = 6*r := by
    linear_combination r*h₂+3*t*b*hr
  have e₃ : 2*r*t*z*A+4*t*c*A = -4*r := by
    linear_combination r*h₃+4*t*c*hr
  unfold quartic
  linear_combination 5/2*e₁ - 10*r/3*e₂ + 5*r^2/2*e₃ - h₀ - r^3*hu

theorem chart_ratio (hm : M.natDegree ≤ 3) (hg : G.natDegree ≤ 1)
    (h : C t*balance M G = (1-X)^4) :
    ∃ r : K, M.coeff 3 = r*M.coeff 0 ∧ quartic r = 0 := by
  have hv (i : ℕ) (hi : 1 < i) := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  have hu := coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by decide : 3 < 4))
  refine ratio (A := G.coeff 0) (B := G.coeff 1) (b := M.coeff 1)
    (c := M.coeff 2) (t := t) ?_ ?_ ?_ ?_ ?_
  · have he := read_row h 0
    norm_num [Finset.sum_range_succ,Nat.choose] at he
    linear_combination he
  · have he := read_row h 1
    norm_num [Finset.sum_range_succ,Nat.choose] at he
    linear_combination he
  · have he := read_row h 2
    norm_num [Finset.sum_range_succ,Nat.choose,hv 2 (by decide)] at he
    linear_combination he
  · have he := read_row h 3
    norm_num [Finset.sum_range_succ,Nat.choose,hv 2 (by decide),hv 3 (by decide)] at he
    linear_combination he
  have he := read_row h 4
  norm_num [Finset.sum_range_succ,Nat.choose,hv 2 (by decide),hv 3 (by decide),
    hv 4 (by decide),hu] at he
  linear_combination he

theorem pair_ratio (hm : M.natDegree = 3) (hg : G.natDegree = 1)
    (h : reducedClock ((X-C a)*(X-C b)) M G = 1) :
    ∃ r : K, -M.eval b = r*M.eval a ∧ quartic r = 0 := by
  have hw := transport_two hm.le hg.le rfl h
  rw [← map_sub] at hw
  have ht := chart_ratio (binary.degree a b hm.le) (binary.degree a b hg.le) hw
  rw [binary.top a b hm.le,binary.bottom] at ht
  norm_num at ht
  exact ht

end J2.TwoFortyFive
