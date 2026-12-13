module

public import J2.Good.Valuation
public import J2.Lower.Exact

/-! # Integral models of several polynomials in a single coordinate -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Good

variable {K : Type*} [Field K]

def dilate (d : K) := compRingHom (C d * X)

@[simp] theorem dilate_X (d : K) : dilate d X = C d * X :=
  X_comp

@[simp] theorem dilate_C (d a : K) : dilate d (C a) = C a :=
  C_comp

theorem derivative_dilate (d : K) (p : Polynomial K) :
    derivative (dilate d p) = C d * dilate d (derivative p) := by
  change derivative (p.comp _) = C d * (derivative p).comp _
  rw [derivative_comp,derivative_C_mul,derivative_X,mul_one]

theorem coeff_dilate (d : K) (p : Polynomial K) (n : ℕ) :
    (dilate d p).coeff n = p.coeff n * d^n := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [map_add,coeff_add,coeff_add,ih,jh,add_mul]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,dilate_C,map_pow,dilate_X,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst n; rfl
    · rw [zero_mul]

theorem integral_family [IsAlgClosed K] (A : ValuationSubring K) {ι : Type*} [Fintype ι]
    (p : ι → Polynomial K) {N : ℕ} (hdeg : ∀ i, (p i).natDegree ≤ N)
    (h0 : ∀ i, (p i).coeff 0 = 1) (hne : ∃ i, (p i).natDegree ≠ 0) :
    ∃ (d : K) (q : ι → Polynomial A), d ≠ 0 ∧ (∀ i, (q i).map A.subtype = dilate d (p i)) ∧
      ∃ i n, n ≠ 0 ∧ (q i).coeff n = 1 := by
  let c := fun j : ι × Fin N => (p j.1).coeff (j.2.val+1)
  have hc : ∃ j, c j ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    have hi' := hdeg i
    refine ⟨⟨i,⟨(p i).natDegree-1,by omega⟩⟩,?_⟩
    have hp : p i ≠ 0 := fun e => hi (by rw [e,natDegree_zero])
    change (p i).coeff ((p i).natDegree-1+1) ≠ 0
    rw [Nat.sub_add_cancel (by omega)]
    exact leadingCoeff_ne_zero.mpr hp
  obtain ⟨d,hd,hmem,⟨i,k⟩,hk⟩ := weighted A c (fun j => j.2.val+1) (fun _ => Nat.succ_pos _) hc
  have ex (j : ι) : ∃ q, Polynomial.map A.subtype q = dilate d (p j) := by
    change dilate d (p j) ∈ lifts A.subtype
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_dilate]
    refine ⟨⟨(p j).coeff n * d^n,?_⟩,rfl⟩
    cases n with
    | zero => simp [h0]
    | succ n =>
      by_cases hn : n < N
      · exact hmem ⟨j,⟨n,hn⟩⟩
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) (by omega)),zero_mul]
        exact A.zero_mem
  choose q hq using ex
  refine ⟨d,q,hd,hq,i,k.val+1,Nat.succ_ne_zero _,Subtype.ext ?_⟩
  change A.subtype ((q i).coeff _) = (1:K)
  rw [← coeff_map,hq,coeff_dilate]
  exact hk

end J2.Good
