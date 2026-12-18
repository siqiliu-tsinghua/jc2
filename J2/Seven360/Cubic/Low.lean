module

public import J2.Seven360.Cubic.Series

/-! # Vanishing before the fifth switched moment -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open PairColumns

theorem nullMoment (h : Horizontal P Q T 3 5 54 18) (h₀ : (row T).rootMultiplicity 0 = 51)
    (hf : Face 3 5 3 2 18 U V f J) (hs : Simple f) (ht : Series Q (P^2) V (U^2) 90 3 1 6)
    (hj : j ≤ 4) (hz : Below Q (P^2) 90 j) : NullResidue Q (y K^j*P^2) 90 := by
  obtain ⟨hp,hd,ho⟩ := h.right_orders
  have hy := (h.minimal.horizontal_right h.right).bound
  obtain ⟨_,hq⟩ := bound_exists (y K^j*P^2) (axis 1)
  obtain ⟨l,R,g⟩ := fraction hy (by decide) hq
  let A := slice Q 90^l
  have hA : A ≠ 0 := pow_ne_zero l hp
  have hD : A*slice Q 90 ≠ 0 := mul_ne_zero hA hp
  change Fraction Q (y K^j*P^2) 90 A R at g
  refine ⟨_,_,hA,g,?_⟩
  by_contra hR
  have g' : Fraction (Q^1) (y K^j*P^2) 90 A R := by rw [pow_one]; exact g
  have hz' : Below (Q^1) (P^2) 90 j := by rw [pow_one]; exact hz
  have hy' : Bound (axis 1) (Q^1) (↑(90:ℕ)) := by rw [pow_one]; exact hy
  have hD' : A*slice (Q^1) 90 ≠ 0 := by rw [pow_one]; exact hD
  have hinf := RatioMoment.infinity g' (by decide) (by decide) hz' hy' (by decide)
    hA (by rw [pow_one]; exact hp) hR h.minimal.keller.swap (by
      rw [pow_one,hd]
      intro d hu
      have hx := degree_mem hu
      rw [degree_pair,h.data.right] at hx
      rw [wt_dir,mul_one,mul_one]
      omega) (by rw [pow_one,hd]; decide)
  rw [pow_one,hd] at hinf
  have hx : (X:K[X])^(2+3*j) ≠ 0 := pow_ne_zero _ X_ne_zero
  have he : A*slice Q 90 ∣ slice R 89*X^(2+3*j) := by
    apply GD.dvd_of_orders hD
    intro t
    rw [rootMultiplicity_mul (mul_ne_zero hR hx)]
    by_cases h₁ : t = 0
    · have hb := cost ht.at_zero g (by decide) hD hR (by decide : 4 < 300) (by
        intro D W hw
        apply X_pow_dvd_iff.mpr
        intro i hi
        rw [slice_coeff]
        exact early hf hs (by decide) hi ⟨D,W,hw,rfl⟩)
      rw [h₁,order_pow X_ne_zero,simple_order (f := (X:K[X])) (by simp) (by simp)]
      omega
    have hm := Cover.two_orders h.ne h₁
    rw [h.degree,h₀] at hm
    have hu := RatioMoment.finite g' (by decide) (by decide) hz' hy' h.minimal.keller.swap
      hD' hR (z := t) (by rw [pow_one,ho]; omega)
    rw [pow_one,ho] at hu
    have := Nat.mul_le_mul (by omega : j+1 ≤ 5) (by omega : 5*(row T).rootMultiplicity t ≤ 15)
    omega
  have := natDegree_le_of_dvd he (mul_ne_zero hR hx)
  rw [natDegree_mul hR hx,natDegree_X_pow] at this
  omega

theorem fiveLow (h : Horizontal P Q T 3 5 54 18) (h₀ : (row T).rootMultiplicity 0 = 51)
    (hf : Face 3 5 3 2 18 U V f J) (hs : Simple f) (ht : Series Q (P^2) V (U^2) 90 3 1 6) :
    Low U V 18 4 := by
  have hv (j : ℕ) (hj : j ≤ 4) : NullResidue Q (y K^j*P^2) 90 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      exact nullMoment h h₀ hf hs ht hj (Below.of_monomials fun i hi => ih i hi (by omega))
  exact fun j hj => ht.read (hv j hj) (by decide) h.right_orders.1 (by decide)

end Cubic

end J2.Seven360
