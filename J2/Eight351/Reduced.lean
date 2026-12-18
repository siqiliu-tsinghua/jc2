module

public import J2.Eight351.Residual
public import J2.Eight351.Factors

/-! # Applying the characteristic nineteen obstruction to a resolved set of nodes -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}
open TripleClock (label)
open TwoFiftyFive.Triple (weightProduct product_map product_outer product_affine)
variable {K : Type*} [Field K] {i : ι}
open TwoFiftyFive.Triple (part part_degree part_insert)
open Eightfold.Mother TripleClock

theorem reduced [CharP K 19] {d : K} {x : ι → K} (hm : Each s m)
    (hh : num s m 8 = 3) (hs : (num s m 1 < 3 ∧ num s m 0 < 7) ∨
      (num s m 1 < 6 ∧ num s m 0 < 6))
    (hp : 0 < s.card) (hd : d ≠ 0) (hi : Set.InjOn x s) (he : Signed s x (sign m) d (C 1))
    (hb : Balanced s x m) : False := by
  let M := part s x m 1
  let R := part s x m 0
  have ht : Cert.Shape M R := by
    simpa only [Cert.Shape,M,R,part_degree] using hs
  obtain ⟨a,b,c,hab,hac,hbc,hf⟩ := Finset.card_eq_three.mp hh
  have hf' : part s x m 8 = (X-C (x a))*(X-C (x b))*(X-C (x c)) := by
    simp [part,sites,hf,hab,hac,hbc,mul_assoc]
  have hv := (factored x hm).2.symm.trans (he.numerator_eq hi hp)
  rw [hf'] at hv
  obtain ⟨q,hb⟩ := hb
  have eq (i : ι) (hs : i ∈ ({a,b,c} : Finset ι)) :
      ∃ k, label k ∧ k*((derivative (part s x m 8)).eval (x i))^3*(M.eval (x i))^2 = q := by
    obtain ⟨hi,ho⟩ := mem_fibre.mp (hf.symm ▸ hs : i ∈ fibre s m 8)
    obtain ⟨k,hk,h₀⟩ := hb i hi ho
    rw [phase_at hm x hi ho,← mul_assoc] at h₀
    exact ⟨k,hk,h₀⟩
  obtain ⟨k,hk,e₁⟩ := eq a (by simp)
  obtain ⟨l,hl,e₂⟩ := eq b (by simp)
  obtain ⟨j,hj,e₃⟩ := eq c (by simp)
  simp [hf',derivative_mul] at e₁ e₂ e₃
  apply Cert.three hk hl hj ht hd hv
  · unfold TripleClock.factor
    linear_combination e₁-e₂
  unfold TripleClock.factor
  linear_combination e₂-e₃

end Reduction

end J2.Eight351
