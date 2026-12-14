module

public import J2.TwoForty.Triple.Higher
public import J2.Residue.Linear

/-! # Combining the three centered residues at order 45 -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q G : Plane K} {f g : Polynomial K} {a z β J : K}

/-- Polynomial subtraction of the three homogeneous terms before the
first source. The shifts n and 2n multiply the lower powers of Q/P. -/
def corrected (P Q : Plane K) (n : ℕ) (c d e : K) :=
  Q^3-P^4-C c*(x K^n*(P^1*Q^2))-C d*(x K^(2*n)*(P^2*Q^1))-
    C e*(x K^(3*n)*(P^3*Q^0))

theorem combine (h₁ : Value P (G^2*Q) 12 512 21 0)
    (h₂ : Value (P^2) (G^2*Q^2) 24 512 33 0)
    (h₃ : Value (P^3) (G^2*Q^3) 36 512 45 0) (c d e : K) :
    Value (P^3) (G^2*corrected P Q 12 c d e) 36 512 45 0 := by
  have u := (h₂.enlarge h₁ (by decide) (by decide)).pad (-c) 12
  have v := (h₁.enlarge h₂ (by decide) (by decide)).pad (-d) 24
  rw [← pow_succ,mul_zero] at u
  rw [← pow_succ',mul_zero] at v
  have h := ((h₃.add u).add v).remove (G^2*(P+C e*x K^36))
  rw [zero_add,zero_add] at h
  convert h using 1
  rw [corrected,map_neg,map_neg]
  ring

theorem Frame.corrected_zero [CharZero K] [IsAlgClosed K]
    (h : Frame P Q a J f) (t : Test G a)
    (ho : Point P Q J g z 0 β) (hg : Fits G z 0 β) (c d e : K) :
    Value ((center a P)^3) ((center a G)^2*corrected (center a P) (center a Q) 12 c d e)
      36 512 45 0 :=
  combine (by simpa using h.power_test t ho hg (by decide : 0 < 1) (by decide))
    (h.power_test t ho hg (by decide : 0 < 2) (by decide))
    (h.power_test t ho hg (by decide : 0 < 3) (by decide)) c d e

end J2.TwoForty.First
