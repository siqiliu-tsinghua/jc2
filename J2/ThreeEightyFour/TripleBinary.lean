module

public import J2.ThreeEightyFour.TripleSystem

/-! # Homogeneous expressions in a linear polynomial and a nonzero constant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial GD.Triples

variable {K : Type*} [Field K]

/-- Homogeneous evaluation with scalar coefficients. -/
def binary {S : Type*} [CommRing S] (ρ : K →+* S) (n : ℕ) (p : ℕ → K) (x y : S) :=
  ∑ i ∈ Finset.range (n+1), ρ (p i)*x^(n-i)*y^i

section
variable {S B : Type*} [CommRing S] [CommRing B] (ρ : K →+* S)
    (n : ℕ) (p : ℕ → K) (x y : S)

theorem binary_zero : binary ρ 0 p x y = ρ (p 0) := by simp [binary]

theorem binary_succ :
    binary ρ (n+1) p x y = ρ (p 0)*x^(n+1)+y*binary ρ n (fun i => p (i+1)) x y := by
  rw [binary,Finset.sum_range_succ',binary,Finset.mul_sum,add_comm]
  simp only [Nat.sub_zero,pow_zero,mul_one,Nat.add_sub_add_right]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ];ring

theorem map_binary (σ : S →+* B) :
    σ (binary ρ n p x y) = binary (σ.comp ρ) n p (σ x) (σ y) := by
  simp [binary,map_sum]

theorem scale_binary (r : S) :
    binary ρ n p (r*x) (r*y) = r^n*binary ρ n p x y := by
  unfold binary
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ht := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [mul_pow,mul_pow]
  conv_rhs => lhs;rw [← Nat.sub_add_cancel ht,pow_add]
  ring

end

theorem represent_le {U P : K[X]} {s : K} (hu : U.natDegree = 1) (hs : s ≠ 0)
    {n : ℕ} (hp : P.natDegree ≤ n) :
    ∃ p : ℕ → K, P = binary C n p U (C s) ∧ (P.coeff n ≠ 0 → p 0 ≠ 0) := by
  induction n generalizing P with
  | zero =>
    exact ⟨fun _ => P.coeff 0, by rw [binary_zero];exact eq_C_of_natDegree_eq_zero (by omega),
      fun h => h⟩
  | succ n ih =>
    have hn : U ≠ 0 := by rintro rfl;rw [natDegree_zero] at hu;contradiction
    let a := P.coeff (n+1)/U.leadingCoeff^(n+1)
    let G := P-C a*U^(n+1)
    have hu' : (U^(n+1)).natDegree = n+1 := by rw [natDegree_pow,hu,mul_one]
    have hd : G.natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      unfold G
      rw [coeff_sub,coeff_C_mul]
      rcases (show n+1 ≤ i from hi).eq_or_lt with rfl|hh
      · rw [show (U^(n+1)).coeff (n+1) = (U^(n+1)).leadingCoeff from
          (congrArg (U^(n+1)).coeff hu'.symm).trans coeff_natDegree,leadingCoeff_pow]
        unfold a
        rw [div_mul_cancel₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn)),sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hh),
        coeff_eq_zero_of_natDegree_lt (hu'.trans_lt hh),mul_zero,sub_self]
    obtain ⟨q,hq,_⟩ := ih (P := C s⁻¹*G) ((natDegree_C_mul_le ..).trans hd)
    let p : ℕ → K := Nat.rec a (fun i _ => q i)
    refine ⟨p,?_,fun h => div_ne_zero h (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn))⟩
    rw [binary_succ]
    change P = C a * U^(n+1)+C s*binary C n q U (C s)
    rw [← hq,← mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,one_mul]
    unfold G
    ring

theorem represent {U P : K[X]} {s : K} (hu : U.natDegree = 1) (hs : s ≠ 0)
    {n : ℕ} (hp : P.natDegree = n) (hn : P ≠ 0) :
    ∃ p : ℕ → K, p 0 ≠ 0 ∧ P = binary C n p U (C s) := by
  obtain ⟨p,he,ht⟩ := represent_le hu hs hp.le
  exact ⟨p,ht (by rw [← hp,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn),he⟩

end J2.ThreeEightyFour.TripleColumn
