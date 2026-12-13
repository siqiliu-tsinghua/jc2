module

public import J2.Approx.Zoom
public import J2.Approx.Nonzero
public import J2.Local.Terminal

/-! # Reading a first error row in shifted coordinates -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {z : K}
  {k m a b q r s c : ℕ} {f g : Polynomial K}

/-- The chart U at z, retaining just the information needed to test
the error of an approximate square. -/
structure Contact (P : Plane K) (z : K) (k a b : ℕ) (U : Plane K) : Prop where
  start : Starts U k
  bound : Bound (inward a b) U (-((a:ℤ)*k))
  shift : ∀ {q : ℕ} {f : Polynomial K}, ErrorRow P q f → ErrorRow U q (f.comp (X+C z))

theorem Shifts.contact {l : ℕ} (path : Shifts r s c l (center z P) Q U V)
    (hp : Starts U k) (hb : Bound (inward a b) U (-((a:ℤ)*k))) : Contact P z k a b U :=
  ⟨hp,hb,fun h => (h.at_center _).shifts path⟩

variable [CharZero K] [IsAlgClosed K]

theorem Contact.order (e : Contact P z (2*m) a b U)
    (h : ErrorRow P q f) (hm : 0 < m) (hb : 0 < b) :
    m ≤ f.rootMultiplicity z ∨ a*(2*m) ≤ b*q+a*f.rootMultiplicity z := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact (e.shift h).order hm e.start e.bound hb

theorem Contact.descend (e : Contact P z (2*m) a b U)
    (h : ErrorRow P q f) (hm : 0 < m) (hb : 0 < b)
    (ht : a*m < b*q) (hg : g.natDegree = m)
    (hsq : border (reindex (inward a b) (-((a:ℤ)*↑(2*m:ℕ))) 1 U) = g^2) :
    ∃ (u : ℕ) (L : Polynomial K),
      ErrorRow (reindex (inward a b) (-((a:ℤ)*↑(2*m:ℕ))) 1 U) u L ∧
      b*q+a*L.natDegree ≤ u+a*(2*m) ∧ u+a*(2*m) ≤ b*q+a*f.rootMultiplicity z := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact (e.shift h).descend hm e.start e.bound hb ht hg hsq

end J2
