module

public import J2.ThreeEightyFour.QuinticClose
import J2.GD.Jet.Support

/-! # Both leading polynomials are supported on multiples of three -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

variable {Z R : K[X]}

omit [IsAlgClosed K] in
theorem Window.linear (s : Window f G Z) : Z.coeff 1 = 0 := by
  by_contra hn
  have ht := (s.stretch (inv_ne_zero hn)).rows
  rw [comp_C_mul_X_coeff,pow_one,mul_inv_cancel₀ hn] at ht
  exact ht.no_first

theorem Window.quadratic (s : Window f G Z) : Z.coeff 2 = 0 := by
  by_contra hn
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (Z.coeff 2)⁻¹ (by decide : 0 < 2)
  have hv' : v ≠ 0 := by
    rintro rfl
    norm_num at hv
    exact hn hv.symm
  have ht := (s.stretch hv').rows
  rw [comp_C_mul_X_coeff,comp_C_mul_X_coeff,s.linear,zero_mul,hv,mul_inv_cancel₀ hn] at ht
  exact ht.no_second

theorem Window.sparse (s : Window f G Z) (i : ℕ) (hi : ¬ 3 ∣ i) : Z.coeff i = 0 := by
  have ht := s.rows
  rw [s.linear,s.quadratic] at ht
  obtain ⟨hd,hh⟩ := ht.gaps
  by_cases hm : i < 13
  · interval_cases i <;> first
    | exact (hi (by decide)).elim
    | simp [s.linear,s.quadratic,s.four,s.five,s.seventh,s.tenth,hd,hh]
  · exact coeff_eq_zero_of_natDegree_lt (s.bound.trans_le (by omega))

theorem Seed.spacing (s : Seed f G R) :
    (∀ i, ¬ 3 ∣ i → f.coeff i = 0) ∧ (∀ i, ¬ 3 ∣ i → G.coeff i = 0) := by
  obtain ⟨Z,hz,_⟩ := s.window
  have ht : Jet 5 1 13 Z f := by
    refine ⟨by decide,by rw [← coeff_zero_eq_eval_zero,hz.unit],s.root.base,?_⟩
    rw [pow_one]
    exact hz.head.symm
  have hf (i : ℕ) (hi : ¬ 3 ∣ i) : f.coeff i = 0 := by
    by_cases hl : i < 13
    · exact ht.spacing hz.sparse i hl hi
    · exact coeff_eq_zero_of_natDegree_lt (by rw [s.left]; omega)
  refine ⟨hf,fun i hi => ?_⟩
  by_cases hl : i < 27
  · exact s.pair.spacing hf i hl hi
  · exact coeff_eq_zero_of_natDegree_lt (by rw [s.right]; omega)

end J2.ThreeEightyFour.Quintic
