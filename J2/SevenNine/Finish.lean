module

public import J2.SevenNine.Remainders

/-! # Exclusion of the seven-to-nine branch with two light roots -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

variable [CharZero K] [IsAlgClosed K]

theorem Ready.impossible (h : Ready P Q u J) : False := by
  obtain ⟨O,hp,ρ,he,ht,hl⟩ := Midpoint.reduce h
  exact Midpoint.obstruction he ht hl

theorem branch (h : Branch P Q H z 36 7 9 30 6 6 1 6 5 4) : False := by
  obtain ⟨_,_,_,_,hc⟩ := input h
  obtain ⟨_,_,_,_,_,hg⟩ := hc.centered
  obtain ⟨_,_,_,_,_,hm⟩ := hg.model
  obtain ⟨_,hr⟩ := hm.mid.shear
  exact hr.impossible

end J2.SevenNine
