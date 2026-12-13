module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Reduction at a prime with weighted normalization

A valuation ring over the chosen prime is used only on a finite collection
of coefficients. Its residue field may be much larger than the prime field.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {K : Type*} [Field K]

theorem over_prime (K : Type*) [Field K] [CharZero K] {p : ℕ} (hp : Nat.Prime p) :
    ∃ A : ValuationSubring K, CharP (IsLocalRing.ResidueField A) p := by
  let R := (Int.castRingHom K).range
  have hn : Ideal.span ({(p : R)} : Set R) ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨⟨_,n,rfl⟩,he⟩ := isUnit_iff_exists_inv.mp h
    have he' : (p:K) * (n:K) = 1 := congrArg Subtype.val he
    have hi : (p:ℤ) * n = 1 := by exact_mod_cast he'
    have hunit : IsUnit (p:ℤ) := IsUnit.of_mul_eq_one _ hi
    have h2 := hp.two_le
    rcases Int.isUnit_iff.mp hunit with h|h <;> omega
  obtain ⟨A,_,hA⟩ := Ideal.image_subset_nonunits_valuationSubring _ hn
  have hmem : (p : K) ∈ A.nonunits := hA ⟨(p : R),Ideal.subset_span rfl,map_natCast _ _⟩
  refine ⟨A,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (IsLocalRing.residue A),IsLocalRing.residue_eq_zero_iff,
    A.valuation_lt_one_iff,← A.mem_nonunits_iff]
  simpa using hmem

theorem weighted [IsAlgClosed K] (A : ValuationSubring K) {ι : Type*} [Fintype ι]
    (p : ι → K) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (hne : ∃ i, p i ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ (∀ i, p i * d ^ w i ∈ A) ∧ ∃ i, p i * d ^ w i = 1 := by
  classical
  obtain ⟨j,hj⟩ := hne
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (p i) (hw i)
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => A.valuation (z i))
    ⟨j,Finset.mem_univ _⟩
  have hzi : z i ≠ 0 := by
    intro he
    obtain ⟨a,ha⟩ := (A.valuation_le_iff ..).mp (hi j (Finset.mem_univ _))
    rw [he,mul_zero] at ha
    apply hj
    rw [← hz,← ha,zero_pow (hw _).ne']
  refine ⟨(z i)⁻¹,inv_ne_zero hzi,?_,i,?_⟩
  · intro k
    obtain ⟨a,ha⟩ := (A.valuation_le_iff ..).mp (hi k (Finset.mem_univ _))
    rw [← hz,← mul_pow,← ha,mul_assoc,mul_inv_cancel₀ hzi,mul_one]
    exact pow_mem a.prop _
  · rw [← hz,← mul_pow,mul_inv_cancel₀ hzi,one_pow]

end J2.Good
