module

public import J2.Eightfold.Pair
public import J2.Discriminant.Equations
public import J2.GD.Positive.Theta

/-! # Reading a radial mother chart by convolution -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial TwoRoots

variable {K : Type*} [Field K] {M G : Polynomial K} {m n : ℕ}
open GD Discriminant

theorem Chart.row (h : Chart m n M G) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1),
      (13-(i:K)-3*((k-i:ℕ):K))*M.coeff i*G.coeff (k-i)) =
      13*((-1:K)^(m+n)*(-1)^(m+n-k)*((m+n).choose k:K)) := by
  have hu : radialClock M G =
      13*(M*G)-GD.radial M*G-3*(M*GD.radial G) := by
    unfold radialClock GD.radial
    ring
  have he := congrArg (fun p : Polynomial K => p.coeff k) h.clock
  rw [hu,coeff_sub,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,
    Discriminant.mul_coeff,Discriminant.mul_coeff,Discriminant.mul_coeff,
    show (1-X:Polynomial K) = C (-1)*(X+C (-1)) by simp; ring,
    mul_pow,← map_pow,coeff_C_mul,coeff_X_add_C_pow,← mul_assoc ((-1:K)^(m+n))] at he
  rw [← he]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GD.radial_coeff,GD.radial_coeff]
  ring

theorem Chart.light_zero (h : Chart m n M G) (k : ℕ) (hk : m < k) :
    M.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (h.light.trans_lt hk)

theorem Chart.aux_zero (h : Chart m n M G) (k : ℕ) (hk : n < k) :
    G.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (h.aux.trans_lt hk)

variable [CharZero K] [IsAlgClosed K]
variable {a b : K} {f S : Polynomial K}

/-- Removing the eightfold pair gives a chart with its exact endpoint ratio. -/
theorem from_pair (h : Clock 2 3 f S 1) (hm : M ≠ 0)
    (dm : M.natDegree = m) (hd : m+3*n=26)
    (hf : f = ((X-C a)*(X-C b))^8*M) (ho : ∀ z : K, f.rootMultiplicity z ≤ 8)
    (hl : ∀ z : K, M.rootMultiplicity z ≤ 1) :
    M.eval a ≠ 0 ∧ ∃ R, Chart m n (C (M.eval a)⁻¹*binary a b m M) R := by
  have hh := mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)
  have dh : ((X-C a)*(X-C b)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  obtain ⟨G,dg,he⟩ := reduced_pair h hh hm dh dm hd hf ho hl
  exact normalized dm.le dg.le hd he

end J2.Eightfold.Mother
