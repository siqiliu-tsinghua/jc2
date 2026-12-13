module

public import J2.TwoTwenty.Columns

/-! # Contribution of the high coefficients of the resonant kernel -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {a c L : K} {k b T Z : Polynomial K}
local notation "D" => GD.radial

def free (k Z : Polynomial K) := k*(D Z+21*Z)-5*D k*Z

theorem free_coeff (k Z : Polynomial K) (j : ℕ) :
    (free k Z).coeff j =
      ∑ i ∈ Finset.range (j+1), ((i:K)+21-5*(j-i))*Z.coeff i*k.coeff (j-i) := by
  rw [free,mul_comm k,mul_assoc 5,mul_comm (D k),coeff_sub,coeff_ofNat_mul,mul_row,
    mul_row,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_add,coeff_ofNat_mul,GD.radial_coeff,GD.radial_coeff,
    Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  ring

theorem Root.z_coeff (h : Root k a c b T) (he : T = C L*k^5+X^21*Z) (i : ℕ) :
    Z.coeff (i+2) = (if i = 0 then 10*c else 0)-L*(k^5).coeff (23+i) := by
  have ht : T.coeff (23+i) = if i = 0 then 10*c else 0 := by
    split
    next hi => rw [hi,Nat.add_zero,h.last]
    next => exact coeff_eq_zero_of_natDegree_lt (by have := h.degree; omega)
  have hz : (X^21*Z).coeff (23+i) = Z.coeff (i+2) := by
    rw [show 23+i = i+2+21 by omega,coeff_X_pow_mul]
  rw [he,coeff_add,coeff_C_mul,hz] at ht
  linear_combination ht

theorem Root.free_more (h : Root k a c b T) (he : T = C L*k^5+X^21*Z) (j : ℕ) :
    (free k Z).coeff (j+2) =
      (21-5*(j+2:K))*Z.coeff 0*k.coeff (j+2) +
      (22-5*(j+1:K))*Z.coeff 1*k.coeff (j+1) +
      (23-5*(j:K))*10*c*k.coeff j +
      L*resonance k.coeff (k^5).coeff j := by
  rw [free_coeff,Finset.sum_range_succ',Finset.sum_range_succ',resonance]
  have hs : (∑ i ∈ Finset.range (j+1),
      ((i:K)+1+1+21-5*((j:K)+2-(i+1+1)))*Z.coeff (i+2)*k.coeff (j-i)) =
      (23-5*(j:K))*10*c*k.coeff j + L*resonance k.coeff (k^5).coeff j := by
    rw [resonance,Finset.mul_sum]
    have h₀ : (23-5*(j:K))*10*c*k.coeff j =
        ∑ i ∈ Finset.range (j+1), if i = 0 then (23-5*(j:K))*10*c*k.coeff j else 0 := by
      simp
    rw [h₀,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.z_coeff he]
    split
    · subst i; rw [Nat.cast_zero,Nat.sub_zero]; ring
    · ring
  simp only [Nat.add_sub_add_right,show j+2-1 = j+1 by omega,Nat.sub_zero,Nat.cast_add,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  unfold resonance at hs
  linear_combination hs

end J2.TwoTwenty
