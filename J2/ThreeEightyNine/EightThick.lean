module

public import J2.ThreeEightyNine.EightFrames
import J2.Eightfold.Clock.EqualEnd
import J2.Eightfold.Clock.SplitEnd

/-! # A first numerator cannot have an affine remainder at all three double sites -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
open Eightfold

namespace Three

theorem no_affine (g : Three P Q R T f J p n) (h : Mother f F L W c)
    {E : K[X]} (hE : E.natDegree ≤ 1)
    (he : ∀ z ∈ group f 8, (numer T F 1).eval z = E.eval z ∧
      (derivative (numer T F 1)).eval z = (derivative E).eval z) : False := by
  rcases g.frames_of_affine h hE he with h₁ | ⟨e,he,h₂⟩
  · exact Clock.Equal.exclude h₁
  · exact Clock.Split.exclude e he h₂

theorem not_thin (g : Three P Q R T f J 2 4) : ¬ Thin P := by
  intro ht
  obtain ⟨F,L,W,c,h⟩ := g.mother
  obtain ⟨E,hE,he⟩ := g.affine h ht
  exact g.no_affine h hE he

end Three

end J2.ThreeEightyNine.Eights
