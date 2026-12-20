module

public import J2.FourHundred.FifteenThreeEnd

/-! # Only the split at five fourths can remain on track 23 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {M : ℕ → K[X]}

theorem Pair.no_integral (h : Pair P Q f z J)
    (hm : Minors.Table Q (P^2) B 100 512 5 M)
    (hc : RationalMinors.Cap 100 300 4 20 512 5 M)
    (u : Integral (center z P) (center z Q) U V g t) : False := by
  obtain ⟨α,ha,hs⟩ := u.major
  obtain ⟨β,hb,hr⟩ := h.minor
  obtain ⟨c,ht⟩ := h.moments (moveY α) (moveY β)
  have e : Test α β c := ⟨ha.trans_ne h.nz,hb,P,Q,B,M,ht,hm,hc⟩
  exact e.impossible (prices h hs hr ht (by simp [moveY,border_along,ha])
    (by simp [moveY,border_along,hb]))

theorem Pair.fourth (h : Pair P Q f z J)
    (hm : Minors.Table Q (P^2) B 100 512 5 M)
    (hc : RationalMinors.Cap 100 300 4 20 512 5 M) :
    ∃ U V g L, Fourth (center z P) (center z Q) U V g L := by
  rcases resolve (h.toFace.chart h.heavy (by decide)) with ⟨_,_,_,_,u⟩|e
  · exact (h.no_integral hm hc u).elim
  exact e

end J2.FourHundred.FifteenThree
