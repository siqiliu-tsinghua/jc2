module

public import J2.Poles.Principal

/-! # A column whose highest coefficient may be nonconstant -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

open Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {g₀ M u D c₀ B k A n : ℕ} {z : K}

structure Principal (D c B k n : ℕ) (P Q : Plane K) (f W : Polynomial K) (J : K) : Prop
    extends Column D c B k P Q f J where
  poly : Poly P Q (2*B) W
  top : (slice P (2*B)).natDegree = n
  secondHeight : Bound (axis 1) Q (↑(3*B:ℕ))

theorem principal_of_orders [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g₀ 2 3 M B u 1 D c₀ k)
    (w : Normal P Q 2 3 A B) (heq : A+B = g₀) (hs : (col H).rootMultiplicity 0 = 1)
    (hi : 2*D+2*A = u*(2*B)+n) (hl : n < 2*B ∨ ∀ t : K, t ≠ 0 → (slice P (2*B)).rootMultiplicity t < 2*B) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Principal D c₀ B k n U V f W J ∧
      CornerBound (dir 1 (↑(u+1:ℕ))) U n (2*B) := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := Poles.principal_of_orders h w heq hi hl
  have hs' : f.rootMultiplicity (-(z^u)) = 1 := by rw [ho,neg_add_cancel,hs]
  exact ⟨U,V,f,W,J,⟨⟨g.monic,g.deg,g.root,⟨_,neg_ne_zero.mpr (pow_ne_zero _ h.root_ne),hs'⟩,
    g.first,g.second,g.jn,g.equation,h.edge.dp,g.bound⟩,g.poly,g.top,g.secondHeight⟩,hp⟩

theorem principal [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g₀ 2 3 M B u 1 D c₀ k)
    (w : Normal P Q 2 3 A B) (heq : A+B = g₀) (hs : (col H).rootMultiplicity 0 = 1)
    (hi : 2*D+2*A = u*(2*B)+n) (hl : n < 2*B) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Principal D c₀ B k n U V f W J ∧
      CornerBound (dir 1 (↑(u+1:ℕ))) U n (2*B) := by
  exact principal_of_orders h w heq hs hi (.inl hl)

end J2.Double
