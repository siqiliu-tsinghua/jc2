module

public import J2.Twenty375.Angular.Profile
public import J2.Check.ScaledJet

/-! # A triangular Euler recurrence in the five defect coefficients -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial GD Ninefold

namespace Angular

variable {K : Type*} [Field K] {F G D U : K[X]} {c t : K} {i j m p : ℕ}

open Check

variable {σ : ℕ → K} {f g d : ℕ → Check.Sum}

def pairing (a b c : ℤ) (f g : ℕ → K) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1),
    ((a:K)*j+(b:K)*((i-j:ℕ):K)+c)*f j*g (i-j)

def row (a b c : ℤ) (f g : ℕ → Check.Sum) (i : ℕ) :=
  foldSums ((List.range (i+1)).map fun j =>
    times (1,a*j+b*((i-j:ℕ):ℤ)+c) (mul (f j) (g (i-j))))

def relation (f g d : ℕ → Check.Sum) (i : ℕ) :=
  add (row (-3) 1 22 f d i) (times (1,-22) (g i))

private theorem eval_row (σ : ℕ → K) (a b c : ℤ) (f g : ℕ → Check.Sum) (i : ℕ) :
    Check.eval σ (row a b c f g i) =
      pairing a b c (Check.eval σ ∘ f) (Check.eval σ ∘ g) i := by
  rw [row,eval_range,pairing]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_times,value_one,Check.eval_mul,Function.comp_apply,Function.comp_apply]
  push_cast
  ring

private theorem difference {x y x' y' : ℕ → K} (a b c : ℤ) (hi : 0 < i)
    (hx : x 0 = 1) (hy : y 0 = 1) (hf : ∀ j < i, x' j = x j)
    (hg : ∀ j < i, y' j = y j) :
    pairing a b c x' y' i-pairing a b c x y i =
      ((a:K)*i+c)*(x' i-x i)+((b:K)*i+c)*(y' i-y i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pairing,pairing,← Finset.sum_sub_distrib,Finset.sum_range_succ,Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (s := Finset.range j)]
  · simp only [Nat.sub_zero,tsub_self,hf _ hi,hg _ hi,hx,hy,Nat.cast_zero]
    ring
  intro k hk
  have := Finset.mem_range.mp hk
  rw [hf _ (by omega),hg _ (by omega),sub_self]

private theorem Profile.rel (h : Profile F G D U) (i : ℕ) :
    pairing (-3) 1 22 F.coeff D.coeff i = 22*G.coeff i := by
  have he : 22*(F*D)-theta 3 1 F D = 22*G := by
    norm_num [theta]
    linear_combination h.relation
  have hh := congrArg (fun p : K[X] => p.coeff i) he
  rw [coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,theta_sum,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => F.coeff j*D.coeff k),
    Finset.mul_sum,← Finset.sum_sub_distrib] at hh
  rw [← hh,pairing]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem Profile.theta (h : Profile F G D U) (hi : i < 22) :
    pairing 3 (-2) 0 F.coeff G.coeff i = 0 := by
  have he := X_pow_dvd_iff.mp (theta_gap h.model) i hi
  rw [GD.theta_sum] at he
  rw [← he,pairing]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem step [CharP K 53] (h : Profile F G D U)
    (hd : ∀ j, Check.eval σ (d j) = D.coeff j)
    (hf : ∀ j < i, Check.eval σ (f j) = F.coeff j)
    (hg : ∀ j < i, Check.eval σ (g j) = G.coeff j)
    (hi : 0 < i) (hl : i ≤ 13)
    (hr : modZero 53 (relation f g d i) = true)
    (ht : if i ≤ 9 then modZero 53 (row 3 (-2) 0 f g i) = true else f i = []) :
    Check.eval σ (f i) = F.coeff i ∧ Check.eval σ (g i) = G.coeff i := by
  have he := eval_modZero (σ := σ) hr
  rw [relation,Check.eval_add,eval_row,eval_times,value_one] at he
  have hu := difference (-3) 1 22 hi h.model.left h.unit
    (x' := Check.eval σ ∘ f) (y' := Check.eval σ ∘ d) hf (fun j _ => hd j)
  rw [h.rel,Function.comp_apply,Function.comp_apply,hd] at hu
  push_cast at hu he
  have hv : 22*(Check.eval σ (g i)-G.coeff i) =
      (22-3*(i:K))*(Check.eval σ (f i)-F.coeff i) := by linear_combination hu-he
  have hx : Check.eval σ (f i) = F.coeff i := by
    split at ht
    next h₁ =>
      have hy := eval_modZero (σ := σ) ht
      rw [eval_row] at hy
      have hz := difference 3 (-2) 0 hi h.model.left h.model.right
        (x' := Check.eval σ ∘ f) (y' := Check.eval σ ∘ g) hf hg
      rw [hy,h.theta (by omega),Function.comp_apply,Function.comp_apply] at hz
      push_cast at hz
      apply mul_left_cancel₀ (Good.natCast_nonzero hi (by omega) : (i:K) ≠ 0)
      apply mul_left_cancel₀ (Good.natCast_nonzero (by omega) (by omega) : ((11+3*i:ℕ):K) ≠ 0)
      push_cast
      linear_combination -11*hz+(i:K)*hv
    next h₁ =>
      rw [ht,Check.eval,coeff_eq_zero_of_natDegree_lt (by have := h.left; omega : F.natDegree < i)]
  refine ⟨hx,?_⟩
  rw [hx,sub_self,mul_zero] at hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
    (by exact_mod_cast (Good.natCast_nonzero (by decide) (by decide) : ((22:ℕ):K) ≠ 0)))

theorem Profile.equation [CharP K 53] (h : Profile F G D U)
    (hf : ∀ j, Check.eval σ (f j) = F.coeff j)
    (hg : ∀ j, Check.eval σ (g j) = G.coeff j)
    (hi : i < 22) {p : Check.Sum}
    (ht : modZero 53 (add (row 3 (-2) 0 f g i) (times (1,-1) p)) = true) :
    Check.eval σ p = 0 := by
  have h₁ : Check.eval σ ∘ f = F.coeff := funext hf
  have h₂ : Check.eval σ ∘ g = G.coeff := funext hg
  have he := eval_modZero (σ := σ) ht
  rw [Check.eval_add,eval_row,eval_times,h₁,h₂,h.theta hi,value_one] at he
  simpa using he

end Angular

end J2.Twenty375
