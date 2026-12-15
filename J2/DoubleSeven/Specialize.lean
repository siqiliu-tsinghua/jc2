module

public import J2.DoubleSeven.Solve

/-! # Specialization of the normalized endpoint response -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] {N A F G H : K[X]} {ε z d b a u w m J : K}
    {n R S α β γ t v l r : K} {P Q Z : Plane K}

open TwoTwentyEight

open Good IsLocalRing

variable {y : K} {U : ValuationSubring K}
    {R' S' α' n' t' w' β' y' : ResidueField U}

local macro "reduce_scalar" : tactic =>
  `(tactic| (repeat' first
      | assumption
      | apply Red.add
      | apply Red.sub
      | apply Red.mul
      | apply Red.pow
      | apply Red.neg
      | apply Red.zero
      | apply Red.one
      | apply Red.ofNat))

theorem Solved.specialize (s : Solved R S α n t w β y)
    (r : Solved R' S' α' n' t' w' β' y')
    (hr : Red U R R') (hs : Red U S S') (ha : Red U α α') (hn : Red U n n')
    (h₀ : (2 : ResidueField U) ≠ 0) (h₁ : d₁ R' S' ≠ 0)
    (h₂ : 24*d₂ R' S'*(R'-α') ≠ 0) : Red U y y' := by
  obtain ⟨w₀,t₀,b₀,y₀⟩ := s
  obtain ⟨w₁,t₁,b₁,y₁⟩ := r
  have hw : Red U w w' := by
    refine Red.solve ?_ ?_ h₁ w₀ w₁
    · unfold sourceW g₂ g₁ g₀; reduce_scalar
    unfold d₁; reduce_scalar
  have ht : Red U t t' := by
    refine Red.solve ?_ (Red.ofNat U 2) h₀ t₀ t₁
    unfold sourceT g₀; reduce_scalar
  have hb : Red U β β' := by
    refine Red.solve ?_ (Red.ofNat U 2) h₀ b₀ b₁
    unfold sourceB g₁; reduce_scalar
  refine Red.solve ?_ ?_ h₂ y₀ y₁
  · unfold response d₂ rhs₀ rhs₁ rhs₂ g₀ g₁ g₂ DoubleSeven.h₀ DoubleSeven.h₁ DoubleSeven.h₂
    dsimp only
    reduce_scalar
  unfold d₂; reduce_scalar

end J2.DoubleSeven
