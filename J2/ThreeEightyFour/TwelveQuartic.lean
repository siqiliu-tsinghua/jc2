module

public import J2.ThreeEightyFour.TwelveBinomial

/-! # Two necessary equations for a depressed quartic -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {R : K[X]} {c d e : K}

def depressed (a b c : K) : K[X] := (X^2+C a)^2+(C b*X+C c)

omit [CharZero K] [IsAlgClosed K] in
theorem reduce_four (a b c : K) :
    X^2+C a ∣ (C b*X+C c)^4 -
      (C (c^4-6*a*b^2*c^2+a^2*b^4) + C (4*b*c*(c^2-a*b^2))*X) := by
  refine ⟨C b^4*X^2+4*C b^3*C c*X+(6*C b^2*C c^2-C a*C b^4),?_⟩
  simp only [map_pow,map_sub,map_add,map_mul,map_ofNat]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem reduce_five (a b c d e : K)
    (h : (70*(X^2+C a)^2*(C d+C e*X)-7*(C b*X+C c)^5).natDegree ≤ 3) :
    70*e-7*b^5 = 0 ∧ 70*d-35*b^4*c = 0 := by
  let T := 70*(X^2+C a)^2*(C d+C e*X)-7*(C b*X+C c)^5
  let L := 70*(2*C a*X^2+C a^2)*(C d+C e*X)-
    7*(10*(C b*X)^3*C c^2+10*(C b*X)^2*C c^3+5*(C b*X)*C c^4+C c^5)
  have hl : L.natDegree ≤ 3 := by unfold L; compute_degree!
  have he : T = L + C (70*e-7*b^5)*X^5 + C (70*d-35*b^4*c)*X^4 := by
    unfold T L
    simp only [map_pow,map_sub,map_mul,map_ofNat]
    ring
  have h₅ := coeff_eq_zero_of_natDegree_lt (show T.natDegree < 5 by exact lt_of_le_of_lt h (by decide))
  have h₄ := coeff_eq_zero_of_natDegree_lt (show T.natDegree < 4 by exact lt_of_le_of_lt h (by decide))
  simp only [he,coeff_add,coeff_C_mul,coeff_X_pow] at h₅ h₄
  constructor
  · simpa [coeff_eq_zero_of_natDegree_lt (show L.natDegree < 5 by omega)] using h₅
  simpa [coeff_eq_zero_of_natDegree_lt (show L.natDegree < 4 by omega)] using h₄

structure Gaps (a b c : K) : Prop where
  first : 40*b*c*(c^2-a*b^2) = b^5
  second : 2*(c^4-6*a*b^2*c^2+a^2*b^4) = b^4*c

omit [IsAlgClosed K] in
theorem gaps (hr : R.natDegree = 14) (hd : (R^2-depressed a b c^7).natDegree ≤ 11) :
    Gaps a b c := by
  have hl : (X^2+C a).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have hh := series7_rem hl (by compute_degree!) (by compute_degree!) (reduce_four a b c) hr hd
  have ht := reduce_five _ _ _ _ _ hh
  exact ⟨by linear_combination ht.1/7,by linear_combination ht.2/35⟩

end J2.ThreeEightyFour.Twelve
