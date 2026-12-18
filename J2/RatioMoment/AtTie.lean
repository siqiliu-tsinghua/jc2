module

public import J2.RatioMoment.Selected

/-! # Reading several moments on one chosen pair of terminal polynomials -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment.Selected
open Polynomial Residue MomentOrder Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V : Plane K} {f : K[X]} {J z : K}
    {k i N r s D c B p q a b w : ℕ}

omit [CharZero K] in
theorem at_tie (h : Selected r s D c B k p q P Q f J z)
    (hp : 0 < p) (hk : 0 < k)
    (path : Shifts r s c k (center z P) (center z Q) U V)
    (t : Tie U V r s k a b)
    (hd : (initialCol U a b (r*k)).natDegree = r*k)
    (hi : b*i+a*(p*(r*k)-1) = a*(w+q*(s*k)))
    (hN : a*(p*(r*k))+(a*(w+q*(s*k))+1) ≤ b*N)
    (hn : 0 < N) (hq : ∀ j ≤ i, Quiet (P^p) (Q^q) N j) :
    ∃ T : K[X], T.degree < ↑(p*(r*k):ℕ) ∧ T.coeff (p*(r*k)-1) = 0 ∧
      (initialCol U a b (r*k))^p ∣ X^w*(initialCol V a b (s*k))^q-T := by
  have hm := Nat.mul_pos hp (Nat.mul_pos (Nat.zero_lt_of_lt h.left) hk)
  have hv := (hq i le_rfl).at_order h.window.monic ((h.order z).trans (by rw [h.root])) hm w
  have hw := h.move hp hk hn (fun j hj => hq _ hj.le) path hv
  obtain ⟨T,hT,hz',hdiv⟩ := hw.weighted_power_leading hm t.ap t.bp t.first
    (t.second.inward_power q) (y_lead K a b w) hi hN hd
  rw [t.second.initial_power] at hdiv
  exact ⟨T,hT,hz'.trans (zero_mul _),hdiv⟩

end J2.RatioMoment.Selected
