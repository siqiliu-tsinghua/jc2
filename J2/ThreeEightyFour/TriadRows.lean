module

public import J2.ThreeEightyFour.TriadSite
public import J2.Coefficients.Shift
public import J2.Residue.Reverse

/-! # The leading two horizontal coefficients of the small output -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

def base (b : K) : K[X] := X*(X-C b)

omit [CharZero K] [IsAlgClosed K] in
theorem base_monic (b : K) : (base b).Monic := monic_X.mul (monic_X_sub_C b)

omit [CharZero K] [IsAlgClosed K] in
theorem base_degree (b : K) : (base b).natDegree = 2 := by
  rw [base,natDegree_mul X_ne_zero (X_sub_C_ne_zero b),natDegree_X,natDegree_X_sub_C]

omit [CharZero K] [IsAlgClosed K] in
theorem both (hb : b ≠ 0) (h₀ : X^n ∣ f) (h₁ : X^n ∣ f.comp (X+C b)) :
    base b^n ∣ f := by
  have hc : IsCoprime X (X-C b) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hb)))
  rw [base,mul_pow]
  exact hc.pow.mul_dvd h₀ (X_sub_C_pow_dvd_iff.mpr h₁)

omit [CharZero K] [IsAlgClosed K] in
theorem quotient (hd : base b^n ∣ f) (he : f.natDegree ≤ 2*n+m) :
    ∃ G : K[X], G.natDegree ≤ m ∧ f = base b^n*G := by
  obtain ⟨G,rfl⟩ := hd
  refine ⟨G,?_,rfl⟩
  by_cases h : G = 0
  · simp [h]
  rw [natDegree_mul (pow_ne_zero n (base_monic b).ne_zero) h,
    natDegree_pow,base_degree] at he
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Site.divides (h : Site P Q) (he : 24+3*n ≤ 8*j+2) :
    X^n ∣ slice P j := by
  obtain ⟨H,z,h⟩ := h
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [slice_coeff]
  by_contra hn
  have hw := h.leading_left.bound _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_pair,mixed_zero,mixed_one,idx_left,idx_right] at hw
  norm_num at hw
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem Pair.divides (h : Pair P Q b) (he : 24+3*n ≤ 8*j+2) :
    base b^n ∣ slice P j := by
  apply both h.bn (h.left.divides he)
  rw [← slice_translateX]
  exact h.right.divides he

structure Rows (P : Plane K) (b c : K) (f : K[X]) : Prop where
  cn : c ≠ 0
  low : f.natDegree ≤ 2
  top : slice P 48 = C c * base b^120
  next : slice P 47 = C c * (base b^118 * (-(48:K[X])*f))

omit [IsAlgClosed K] in
theorem Pair.rows (h : Pair P Q b) : ∃ c f, Rows P b c f := by
  obtain ⟨G,hG,he⟩ := quotient (n := 120)
    (h.divides (j := 48) (by decide)) (m := 0) (h.rp.slice_degree (by decide))
  have ht := eq_C_of_natDegree_eq_zero (show G.natDegree = 0 by omega)
  let c := G.coeff 0
  have hp : slice P 48 = C c * base b^120 := by rw [he,ht,mul_comm]
  have hc : c ≠ 0 := by
    intro hh
    have hh' := MvPolynomial.mem_support_iff.mp h.mp
    rw [← show (slice P 48).coeff 240 = P.coeff (idx 240 48) from slice_coeff _ _ _,hp,hh] at hh'
    simp at hh'
  obtain ⟨F,hF,hf⟩ := quotient (h.divides (n := 118) (j := 47) (by decide))
    (m := 2) (h.rp.slice_degree (by decide))
  refine ⟨c,C ((-48*c)⁻¹)*F,hc,?_,hp,?_⟩
  · exact (natDegree_C_mul_le _ _).trans hF
  rw [hf]
  have h₁ : C ((-48)*c) * C ((-48*c)⁻¹) = (1:K[X]) := by
    rw [← map_mul,mul_inv_cancel₀ (by simp [hc]),map_one]
  rw [map_mul,map_neg,map_ofNat] at h₁
  linear_combination -base b^118 * F * h₁

end J2.ThreeEightyFour.Triad
