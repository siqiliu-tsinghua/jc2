module

public import J2.FourHundred.FifteenThreeBasis

/-! # Cancellation of the second unweighted moment -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Hankel Minors
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ} {α β : K[X]} {D : Plane K}
  {M : ℕ → K[X]} {c : ℕ → ℕ → ℕ → K}

theorem Test.small (s : Test α β c) (hi : i ≤ 24) (hj : j ≤ 2)
    (hc : 21+j < i) (hv : ∀ p ≤ 10, ∀ k < i, c p 0 k = 0) : c j 0 i = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let H := Matrix.of fun a b : Fin (j+1) => c (a.val+b.val) 0 i
    have hz : H.det = 0 := by
      apply s.singular (d:=j) (n:=(j+1)*i) (by omega) (fun _ => 0) (fun _ => i)
        (fun _ => 0) (fun a => by omega)
      · simpa only [pow_zero,mul_one] using powers_free α j
      · simp
      · exact lt_of_le_of_lt (Nat.mul_le_mul (show j+1 ≤ 3 by omega) hi) (by decide)
      · nlinarith only [Nat.mul_lt_mul_of_pos_left hc (Nat.succ_pos j)]
      · exact fun a b k hk => hv _ (by omega) _ hk
    have ht : (H.submatrix id Fin.revPerm).IsLowerTriangular := by
      intro a b hab
      change c (a.val+(Fin.rev b).val) 0 i = 0
      rw [Fin.val_rev]
      change a.val < b.val at hab
      exact ih _ (by omega) (by omega) (by omega)
    by_contra hn
    have he := Matrix.det_permute' Fin.revPerm H
    rw [hz,mul_zero,Matrix.det_of_isLowerTriangular _ ht] at he
    refine Finset.prod_ne_zero_iff.mpr ?_ he
    intro a _
    change c (a.val+(Fin.rev a).val) 0 i ≠ 0
    rwa [Fin.val_rev,show a.val+(j+1-(a.val+1)) = j by omega]

theorem Test.cancel (s : Test α β c) (h : Prices c) : c 2 0 24 = 0 := by
  apply s.small (by decide) (by decide) (by decide)
  suffices ∀ i ≤ 24, ∀ p ≤ 10, ∀ k < i, c p 0 k = 0 from this 24 le_rfl
  intro i hi
  induction i with
  | zero => intro _ _ _ hk; omega
  | succ i ih =>
    intro p hp k hk
    by_cases e : k < i
    · exact ih (by omega) p hp k e
    have : k = i := by omega
    subst k
    by_cases hc : 21+p < i
    · exact s.small (by omega) (by omega) hc (ih (by omega))
    exact h.vanish hp (by decide) (by omega) (by omega)

end J2.FourHundred.FifteenThree
