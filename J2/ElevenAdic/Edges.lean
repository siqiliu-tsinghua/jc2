module

public import J2.ElevenAdic.Lead

/-! # The leading angular equations at both ends, including coincident edge weights -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

theorem Index.range (hi : Index j k) (hd : 1 ≤ i) (hu : i ≤ 29) :
    wt j (j+k) i ≤ height j k ∧
      (wt j (j+k) i = height j k → i = 1 ∨ i = 29) := by
  cases hi <;> norm_num [wt,west,east,height] <;> omega

theorem end_coeff (R : Type*) [CommRing R] [IsDomain R] (hi : i = 1 ∨ i = 29) :
    (X*(X-1)^28 : R[X]).coeff i = 1 := by
  rcases hi with rfl|rfl
  · rw [coeff_X_mul,coeff_zero_eq_eval_zero]
    norm_num
  · rw [coeff_X_mul]
    have h := ((monic_X_sub_C (1:R)).pow 28).coeff_natDegree
    rwa [natDegree_pow,natDegree_X_sub_C,mul_one,map_one] at h

namespace Zoom

variable (h : Zoom O j k) {d : ℕ}

theorem bracket_eq :
    bracket 5 3 (shift h.s.f) (shift h.s.g) =
      C (h.ρ^height j k*(h.param 3*h.s.J))*(X*(X-1)^28) := by
  rw [← mul_assoc (h.ρ^_),← h.source,bracket]
  push_cast
  linear_combination X*shift_angle h.s

theorem divided (hd : 1 ≤ d) (hu : d ≤ 29) :
    ∑ i ∈ Finset.range (d+1), h.term d i =
      h.ρ^(height j k-wt j (j+k) d)*(h.param 3*h.s.J)*
        (X*(X-1)^28 : Polynomial O).coeff d := by
  have hv := (h.s.index.range hd hu).1
  apply mul_left_cancel₀ (pow_ne_zero (wt j (j+k) d) h.nz)
  rw [Finset.mul_sum,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hv,
    ← coeff_C_mul,← h.bracket_eq,row_coeff]
  exact Finset.sum_congr rfl fun i hi => h.term_coeff d (by simpa using hi)

theorem edges (hd : 1 ≤ d) (hu : d ≤ 29) :
    lead j k d h.U h.V =
      if wt j (j+k) d = height j k then h.mass else 0 := by
  have he := congrArg red (h.divided hd hu)
  rw [map_sum,map_mul,map_mul,map_pow] at he
  have ht : lead j k d h.U h.V = ∑ i ∈ Finset.range (d+1), red (h.term d i) :=
    Finset.sum_congr rfl fun _ hi => (h.term_reduce d (by simpa using hi)).symm
  rw [ht,he]
  have hv := h.s.index.range hd hu
  split
  · rename_i hh
    rw [end_coeff _ (hv.2 hh),hh,Nat.sub_self,pow_zero,one_mul,map_one,mul_one]
    rfl
  rw [h.rz,zero_pow (by omega),zero_mul,zero_mul]

end Zoom

end J2.ElevenAdic
