module

public import J2.OneNinetySix.Septic
public import J2.OneNinetySix.Frobenius
public import J2.Good.Frobenius
public import J2.TwoSeven.Specialize

/-! # A place above 1009 for the coefficient of the quartic -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Polynomial Good IsLocalRing Check

def integralPoly : ℤ[X] :=
  X^7 - C 455*X^6 + C 85995*X^5 - C 8813385*X^4 + C 531226395*X^3 -
    C 18888967125*X^2 + C 367752874545*X - C 3030300839475

theorem integral_degree : integralPoly.Monic ∧ integralPoly.natDegree = 7 := by
  have hh : integralPoly.natDegree ≤ 7 := by unfold integralPoly; compute_degree!
  have hc : integralPoly.coeff 7 = 1 := by simp [integralPoly,coeff_X_pow,coeff_X]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 7 hh hc,
    natDegree_eq_of_le_of_coeff_ne_zero hh (hc ▸ one_ne_zero)⟩

theorem integral_irreducible : Irreducible integralPoly := by
  apply irreducible_of_no_fixed (by decide : Nat.Prime 61) integral_degree.1
    (by rw [integral_degree.2]; decide)
  intro K _ _ x hx n hn hd
  let σ : ℕ → K := fun _ => x
  have h₂ : value σ 2 = x := value_prime σ (by decide)
  have hv : Check.eval σ rule = 0 := by
    simp only [integralPoly,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom] at hx
    simp only [rule,Check.eval,value_pow,h₂]
    push_cast at hx ⊢
    linear_combination hx
  rw [integral_degree.2] at hd
  rw [← h₂]
  interval_cases n
  · exact eval_noFixed hv fixed1
  · exact eval_noFixed hv fixed2
  · exact eval_noFixed hv fixed3

theorem specialize {K : Type*} [Field K] [CharZero K] {b : K} (h : septic b = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 1009 ∧ Red A b 342 := by
  have hz : aeval (168*b) integralPoly = 0 := by
    simp only [integralPoly,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom]
    unfold septic at h
    push_cast
    linear_combination 4084101*h
  have hp : aeval ((↑(168*342:ℕ)):ZMod 1009) integralPoly = 0 := by
    simp only [integralPoly,map_add,map_mul,map_pow,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom]
    decide +kernel
  obtain ⟨A,hA,w⟩ := over_root TwoSeven.prime integral_degree.1 integral_irreducible hz hp
  have hn : (168 : ResidueField A) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 1009]; decide
  exact ⟨A,hA,w.solve (Red.lit A 168) hn rfl (by norm_num)⟩

end J2.OneNinetySix
