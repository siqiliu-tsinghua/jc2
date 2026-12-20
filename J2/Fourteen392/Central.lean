module

public import J2.Fourteen392.Eleven
public import J2.Fourteen392.Project

/-! # The three even moments and their Frobenius images -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open ClockReduction IsLocalRing
open scoped Classical
variable {K ι : Type*} [Field K] {S T U : Finset ι} {O : ValuationSubring K}
    {x y : ι → O} {a b d c : O} {w : ι → ℤ} {u : ResidueField O}
    {i j : ι} {h : ι → K} {l m n : ℕ}


variable {P Q : Plane K} {f : K[X]} {J γ δ : K}
variable {s t : Finset K} {x' y' : K → O}

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [CharP K 29] {v : ι → K} {α β κ r z : K} {e : ι}

def quintic (z : K) := z^5+20*z^4+16*z^3+9*z^2+2*z+18

theorem propagate (hb : β ≠ 0) (hv : ∀ i ∈ S, v i^3 = β*h i^4)
    (hn : m = 1120 + n*841) (hs : (∑ i ∈ S, h i^n*v i) = 0) :
    (∑ i ∈ S, h i^m*v i) = 0 := by
  have hh := congrArg (iterateFrobenius K 29 2) hs
  rw [map_zero,map_sum] at hh
  apply mul_left_cancel₀ (pow_ne_zero 280 hb)
  rw [mul_zero,← hh,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [iterateFrobenius_def,show 29^2 = 841 by decide,mul_pow,← pow_mul,hn,pow_add,
    show v i^841 = (β*h i^4)^280*v i by rw [← hv i hi,← pow_mul,← pow_succ],
    mul_pow,← pow_mul]
  ring

theorem vanish (hm : Moments S h v) (hb : β ≠ 0)
    (hv : ∀ i ∈ S, v i^3 = β*(h i^2+1)^4)
    (he : ∀ i ∈ S, h i*quintic (h i^2) = 0) :
    (∑ i ∈ S, quintic (h i^2)*v i) = 0 := by
  let u (i : ι) := h i^2+1
  have h₀ : (∑ i ∈ S, u i^0*v i) = 0 := by simpa using hm 0 (by decide)
  have h₁ : (∑ i ∈ S, u i^1*v i) = 0 := by
    simp only [u,pow_one,add_mul,Finset.sum_add_distrib,hm 2 (by decide),zero_add,one_mul]
    simpa using h₀
  have h₂ : (∑ i ∈ S, u i^2*v i) = 0 := by
    trans (∑ i ∈ S, h i^4*v i)+2*(∑ i ∈ S, h i^2*v i)+(∑ i ∈ S, h i^0*v i)
    · rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold u; ring
    rw [hm 4 (by decide),hm 2 (by decide),hm 0 (by decide),mul_zero,zero_add,zero_add]
  have h₃ := propagate (h := u) hb hv (m := 1120) (by decide) h₀
  have h₄ := propagate (h := u) hb hv (m := 1961) (by decide) h₁
  have h₅ := propagate (h := u) hb hv (m := 2802) (by decide) h₂
  trans ∑ i ∈ S, (16*u i^2+23*u i^1+18*u i^0+22*u i^1120+28*u i^1961+27*u i^2802)*v i
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [pow_zero,mul_one,pow_one]
    exact congrArg (· * v i) (Project.project (h i^2) (by
      change h i^2*quintic (h i^2) = 0
      linear_combination h i * he i hi)).symm
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,h₀,h₁,h₂,h₃,h₄,h₅,
    mul_zero,zero_add]

theorem no_eleven (hx : Set.InjOn h S) (hs : sites S h = eleven K)
    (hm : Moments S h v) (hb : β ≠ 0)
    (hv : ∀ i ∈ S, v i^3 = β*(h i^2+1)^4) : False := by
  have he (i : ι) (hi : i ∈ S) : h i*quintic (h i^2) = 0 := by
    have hh := sites_eval h hi
    rw [hs,eleven] at hh
    simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat] at hh
    unfold quintic
    linear_combination hh
  have hz : (sites S h).eval 0 = 0 := by rw [hs]; simp [eleven]
  rw [sites,eval_prod,Finset.prod_eq_zero_iff] at hz
  obtain ⟨i,hi,h₀⟩ := hz
  simp only [eval_sub,eval_X,eval_C,zero_sub,neg_eq_zero] at h₀
  have ht := vanish hm hb hv he
  rw [Finset.sum_eq_single_of_mem i hi] at ht
  · have hh := hv i hi
    rw [h₀] at ht hh
    simp [quintic] at ht hh
    have hn : (18:K) ≠ 0 := by
      exact_mod_cast natCast_nonzero (K := K) (p := 29) (by decide : 0 < 18) (by decide)
    have hu : v i = 0 := ht.resolve_left hn
    exact hb (by rw [← hh,hu,zero_pow (by decide : 3 ≠ 0)])
  intro j hj hj'
  have hn : h j ≠ 0 := fun he => hj' (hx hj hi (he.trans h₀.symm))
  rw [(mul_eq_zero.mp (he j hj)).resolve_left hn,zero_mul]


end J2.Fourteen392
