module

public import J2.DoubleSix.Integral
public import J2.DoubleSix.Quad

/-! # The sixfold point on the double cover at degree 270 -/

@[expose] public section
noncomputable section
namespace J2.DoubleSix
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}
variable [CharZero K] [IsAlgClosed K]

theorem eleventh (g : Routed P Q H z 2 3 72 18 72 18 9 2 18 7 6 ⟨72,18,[]⟩) :
    False := by
  obtain ⟨A,B,J,t,h,hp,hq⟩ := input g
  rcases opening (h.chart (h.heavy t rfl) (by decide)) h.index with
    ⟨_,_,_,hu⟩|⟨_,_,_,_,hu⟩
  · exact hu.impossible h hp hq
  exact hu.impossible h hp hq

end J2.DoubleSix
