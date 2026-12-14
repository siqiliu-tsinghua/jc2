module

public import J2.TwoForty.Eleven.Final

/-! # The twelvefold parent of the elevenfold angle -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem twelve {γ : ℕ} (g : ParentColumn P Q 45 60 36 3 γ)
    (h : Chart P Q 3 4 15 3 12) : False := by
  let A := fun U V : Plane K => ∃ f J, InnerEleven U V f J
  have t : Nested P Q 36 48 A :=
    single_nested h (by decide +kernel) (d := 3) (e := 2) (j := 11) (by decide +kernel)
      (fun hf h₀ hs hp hq => ⟨_,_,hf,h₀,hs,hp,hq⟩)
  have hs : Stable A := by
    rintro U V i a hi ⟨f,J,w⟩
    exact ⟨f,J,w.toFace.shear a hi,w.root,w.simple,diagonal_shift w.hp a,diagonal_shift w.hq a⟩
  obtain ⟨_,_,⟨f,J,w⟩,hp,hq⟩ := g.cap t hs (N := 40) (j := 3) (i := 16) (d := 9) (e := 12)
    (by rintro U V ⟨f,J,w⟩ hv; exact w.pole hv rfl) rfl rfl rfl rfl
  exact AtEleven.impossible w hp hq

theorem eighth (h : PositiveSide P Q H 3 4 60 45 15 33 12 4 1 3 15 3) : False := by
  obtain ⟨_,_,g,t⟩ := side_parent h (γ := 5) rfl rfl (by decide) (by decide) (by decide)
  exact twelve g t

end J2.TwoForty
