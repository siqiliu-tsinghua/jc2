module

public import J2.TallSeventeen.Moments
public import J2.TallSeventeen.Powers
public import J2.TwoFiftyTwo.Seventeen.Input

/-! # The direct seventeenfold root at degree 306 -/

@[expose] public section
noncomputable section
namespace J2.TallSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {H : K[X]} {z J : K}

omit [IsAlgClosed K] in
theorem Reduced.impossible {d b g : ℕ} {D B F : K[X]} (h : Reduced d b g D B F)
    (hw : 2*d+b = 10) (hs : d+b+g = 8) : False := by
  have hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hd with rfl|rfl|rfl|rfl
  · exact impossible2 (by convert h using 1 <;> omega)
  · exact impossible3 (by convert h using 1 <;> omega)
  · exact impossible4 (by convert h using 1 <;> omega)
  exact impossible5 (by convert h using 1 <;> omega)

theorem obstruction (h : Column 27 4 P Q R H J) : False := by
  obtain ⟨P,Q,R,h,hp⟩ := position h
  obtain ⟨M,w⟩ := h.moments (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := flat h w hp
  obtain ⟨_,_,_,a⟩ := h.marked.site
  obtain ⟨T,t⟩ := LongSeventeen.tail h.marked
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff h.marked t a (h.values w) h₁ h₂ h₃
  obtain ⟨D,B,G,_,_,hd,hb,hm,hs,hT,he,_⟩ := LongSeventeen.split_clock h.marked t
  rw [hT] at hv hw
  exact (normalize hd hb he hv hw).impossible hm (by omega)

theorem exclude (h : Branch P Q G z 102 2 3 75 27 3 1 6 2 17) : False := by
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  have hm := TwoFiftyTwo.seventeen_mark h (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) g.toFace
  have hc : Column 27 4 (center (z^3) U) (center (z^3) V)
      (center (z^3) W) ((GD.unitLeading (col G)).comp (X+C (z^3))) L :=
    ⟨g.translate _,hm.root,hm.light,hm.multiple⟩
  exact obstruction hc

end J2.TallSeventeen
