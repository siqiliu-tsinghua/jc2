module

public import J2.Seventeen378.Columns
public import J2.Seventeen378.Moments
public import J2.Seventeen378.Powers

/-! # Seventeenfold branches at degree 378 -/

@[expose] public section
noncomputable section
namespace J2.Seventeen378
open Polynomial
open scoped Classical

open Residue Seventeen TallSeventeen

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {H : K[X]} {z J : K}

omit [IsAlgClosed K] in
theorem impossible {d b g : ℕ} {D B F : K[X]} (h : Reduced d b g D B F)
    (hw : 2*d+b = 16) (hs : d+b+g = 10) : False := by
  have hd : d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hd with rfl|rfl|rfl
  · exact impossible6 (by convert h using 1 <;> omega)
  · exact impossible7 (by convert h using 1 <;> omega)
  exact impossible8 (by convert h using 1 <;> omega)

theorem obstruction (h : Column 33 4 P Q R H J) : False := by
  obtain ⟨P,Q,R,h,hp⟩ := position h
  obtain ⟨M,w⟩ := h.moments (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := flat h w hp
  obtain ⟨_,_,_,a⟩ := h.marked.site
  obtain ⟨T,t⟩ := LongSeventeen.tail h.marked
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff h.marked t a (h.values w) h₁ h₂ h₃
  obtain ⟨D,B,G,_,_,hd,hb,hm,hs,hT,he,_⟩ := LongSeventeen.split_clock h.marked t
  rw [hT] at hv hw
  exact impossible (normalize hd hb he hv hw) hm (by omega)

theorem track29 (g : Routed P Q G z 2 3 93 33 93 33 3 1 6 2 17 ⟨93,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := column g.toBranch
  exact obstruction h

end J2.Seventeen378
