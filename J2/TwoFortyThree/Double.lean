module

public import J2.Eightfold.Mark

/-! # The height-21 column with one or two octuples -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyThree
open Polynomial Residue Poles Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K} {γ : ℕ}

theorem impossible21 (h : Data 2 3 3 2 21 γ P Q R f J) (hγ : 0 < γ)
    (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : f.rootMultiplicity z = 8) : False := by
  have hs : Mark 21 f z := ⟨by decide,hz,ht,ho,.inl (.inr rfl)⟩
  have hr := third h.toFace hs (h.table.forward 30) rfl
  obtain ⟨U,V,W,g,hu,hv⟩ := h.bounds_of_residue (z := z) hγ (by decide)
    (by decide) (p := 6) (by decide) rfl (by omega) (by omega) hr
  exact hs.impossible g.toFace hu hv

theorem second (h : Branch P Q H z 81 2 3 60 21 3 1 3 2 8) : False := by
  obtain ⟨U,V,R,j,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  have hm := mark h (by decide) (by decide) (by decide +kernel)
  exact impossible21 g (by decide) hm.zero hm.orders hm.here

end J2.TwoFortyThree
