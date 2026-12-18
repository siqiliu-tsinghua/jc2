module

public import J2.Seven360.Fourth.Match

/-! # The two algebraic alternatives at the inner sites -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Fourth

open TwoTwentyEight DoubleSeven Seven348.Cleared Seven348.Triple
open Residue hiding line

variable {K : Type*} [Field K] {P Q U V Z : Plane K} {s : Finset K}
    {f T N H L F G M A B D R : K[X]} {ε g J a b c d z w u : K} {n i j k : ℕ}


variable [CharZero K] [IsAlgClosed K] {N' H' L' O E Y Z₀ : K[X]} {f₀ g₀ : K}

theorem Interior.close (t : Interior P Q f M A N H L J z)
    (h : Same (pairBase z^2) N H L N' H' L') (hn : N'.natDegree ≤ 1)
    (hd : determinant N' H' L'+C c*pairBase z^4 = C d) : False := by
  obtain ⟨⟨_,_,x⟩,⟨_,_,y⟩,⟨_,_,hx⟩,⟨_,_,hy⟩⟩ := t.data
  obtain ⟨h₀,h₁⟩ := flat_at hd (base_zero z)
  obtain ⟨h₂,h₃⟩ := flat_at hd (base_neg z)
  exact finish t.sites t.distinct (x.change h.less (base_zero z)) (y.change h.less (base_neg z))
    (hx.change h (base_zero z)) (hy.change h (base_neg z)) h₁ h₃ hn (h₀.trans h₂.symm)

theorem Interior.regular (t : Interior P Q f M A N H L J z)
    (h : Same (pairBase z^2) N H L N' H' L') (hn : N'.natDegree ≤ 1)
    (hd : (N'*L'-H'^2).natDegree ≤ 0) : False := by
  apply t.close (c := 0) (d := (N'*L'-H'^2).coeff 0) h hn
  rw [map_zero,zero_mul,add_zero]
  exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)

theorem Interior.quadratic (t : Interior P Q f M A N H L J z)
    (p : Diagonal.Profile (z^2) b c f₀ g₀ O E Y Z₀) (h₀ : A.eval z = A.eval (-z))
    (h : Same (pairBase z) N H L N' H' L')
    (h' : b = 0 → Same (pairBase z^2) N H L N' H' L')
    (hN : N' = C f₀*X+C g₀)
    (hH : H' = pairPoly (z^2) O E) (hL : L' = pairPoly (z^2) Y Z₀) : False := by
  obtain ⟨⟨_,_,x⟩,⟨_,_,y⟩,_⟩ := t.data
  have hz : z ≠ 0 := fun e => t.distinct (by rw [e,neg_zero])
  have hg := symmetric p hz (x.change h (base_zero z)) (y.change h (base_neg z))
    h₀ hN hH hL
  obtain ⟨hb,_,hd⟩ := flat p hz hg hN hH hL
  exact t.close (h' hb) (by rw [hN];compute_degree!) hd

end Fourth

end J2.Seven360
