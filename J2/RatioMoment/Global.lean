module

public import J2.RatioMoment.Control

/-! # The first nonzero row after global vanishing of lower quotient moments -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue PairColumns

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V : Plane K} {F : K[X]}
    {r s A B M u v e N n p j i d : ℕ}

/-- It suffices for earlier moments to vanish after summing over the roots.
The numerator on the horizontal chart may be changed by a shear. -/
theorem first_test (h : Horizontal P Q T r s A B) (hK : Keller P R) (ha : B ≤ A)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (hM : (row T).rootMultiplicity 0 = M)
    (hp : 0 < p) (hn : 0 < n) (hv : 0 < v)
    (ht : Series (P^n) (R^p) U V (n*(r*B)) u v e)
    (hu : (border U).Monic) (hd : (border U).natDegree = n*(r*B))
    (hi : i < N) (hf : F.natDegree ≤ d)
    (he : ∀ j ≤ d, (e+u*j)*B < i*B+v*((j+1)*M))
    (h₀ : ∀ j ≤ d, ∀ l < i, ∀ c : K, AtIndex U (vertical (X^j)*V) (n*(r*B)) N l c → c = 0) :
    AtIndex U (vertical F*V) (n*(r*B)) N i 0 := by
  have h₁ := (h.minimal.horizontal h.left).bound
  have ht₀ := (h₁.slice_pow n).trans_ne (pow_ne_zero n h.top_orders.1)
  refine poly hi hu hd (w := d) ?_ F hf
  intro j hj
  apply ht.read _ hv ht₀ hi
  induction j using Nat.strong_induction_on with
  | h j ih =>
    refine only_of_orders h hK h.data.left h.data.left_pos h₁ h.top_orders ha hs hM
      hp hn (Below.of_monomials (fun l hl => ih _ hl (by omega))) ht hv hi (he _ hj) ?_
    intro D W hw
    apply X_pow_dvd_iff.mpr
    intro l hl
    rw [slice_coeff]
    exact h₀ _ hj _ hl _ ⟨_,_,by rw [map_pow,vertical_X]; exact hw,rfl⟩

end J2.RatioMoment
