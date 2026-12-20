module

public import J2.Fourteen392.FormPowers
public import J2.Fourteen392.Near

/-! # 角方程与留数和的 Frobenius 周期 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open scoped Classical

variable {K : Type*} [Field K] {F G : K[X]} {z : K}

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
variable [CharP K 29] {ι : Type*} {S : Finset ι} {Y v : ι → K} {k : ℕ}

open FivePairs

theorem quarter (h : Quartic (2*z)) :
    z^4+6*z^3+16*z^2+21*z^1+15*z^0 = 0 := by
  have hp := CharP.cast_eq_zero K 29
  norm_num at hp
  unfold Quartic at h
  linear_combination -12*h+(1533749*z^4-76866*z^3+77984*z^2-2343*z+27)*hp

theorem fixed_sum (hs : ∀ i ∈ S, v i^(29^k : ℕ) = v i) :
    (∑ i ∈ S, v i)^(29^k : ℕ) = ∑ i ∈ S, v i := by
  change iterateFrobenius K 29 k _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl hs

theorem avoid_four (hc : Quartic (2*(∑ i ∈ S, v i)^3))
    (hs : ∀ i ∈ S, v i^(29^4 : ℕ) = v i) : False := by
  apply Frob.missFour _ (fixed_sum hs)
  linear_combination quarter hc

theorem period_three (hk : 29^k % 3 = 1) (hx : (z^3)^(29^k : ℕ) = z^3) :
    z^(29^(k*3) : ℕ) = z := by
  let φ := iterateFrobenius K 29 k
  let t := (z^3)^(29^k/3 : ℕ)
  have ht : φ t = t := by
    dsimp only [t]
    rw [map_pow,show φ (z^3) = z^3 from hx]
  have hz : φ z = t*z := by
    dsimp only [φ,t]
    rw [iterateFrobenius_def,← pow_mul,← pow_succ]
    congr 1
    omega
  have he : φ (φ (φ z)) = z := by
    rw [hz,map_mul,ht,hz,map_mul,ht,map_mul,ht,hz]
    by_cases h : z = 0
    · simp [h]
    apply mul_right_cancel₀ (pow_ne_zero 2 h)
    have hh : φ (z^3) = z^3 := hx
    rw [map_pow,hz] at hh
    linear_combination hh
  simpa only [φ,iterateFrobenius_def,← pow_mul,show k*3 = k+k+k by omega,pow_add] using he

theorem avoid_even (hc : Quartic (2*z^3)) (hk : k % 4 = 2)
    (hz : z^(29^k : ℕ) = z) : False := by
  have h := quarter hc
  have hf : (z^3)^(29^4 : ℕ) = z^3 := Frob.fixedFour h
  have hr (m : ℕ) : (z^3)^(29^(4*m+2) : ℕ) = (z^3)^(29^2 : ℕ) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 4*(m+1)+2 = 4+(4*m+2) by omega,pow_add, pow_mul,hf,ih]
  apply Frob.missTwo h
  rw [← hr (k/4),show 4*(k/4)+2 = k by omega,pow_right_comm,hz]

theorem avoid_sites (hc : Quartic (2*(∑ i ∈ S, v i)^3))
    (hv : ∀ i ∈ S, v i^3 = bary S Y i^4)
    (hk : k*3 % 4 = 2) (hk' : 29^k % 3 = 1)
    (hs : ∀ i ∈ S, Y i^(29^k : ℕ) = Y i) : False := by
  apply avoid_even hc hk
  refine fixed_sum fun i hi => period_three hk' ?_
  rw [hv i hi]
  let φ := iterateFrobenius K 29 k
  change φ _ = _
  rw [map_pow]
  congr 1
  rw [bary,map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [map_div₀,map_sub,show φ (Y j) = Y j from hs j (Finset.mem_of_mem_erase hj),
    show φ (Y i) = Y i from hs i hi]

end J2.Fourteen392
