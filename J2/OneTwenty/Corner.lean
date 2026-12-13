module

public import J2.Double.Boundary
public import J2.HundredEight.FourTerminal
public import J2.Seven.End

/-!
# The two configurations with crossing (28,8) in degree 120

In the chart with the nonconstant highest coefficient, use the
polynomial residue to reach the very same transposed moment system.
-/

@[expose] public section
noncomputable section
namespace J2.OneTwenty
open Double Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z J : K} {f W : Polynomial K} {A b k : ℕ}

theorem input (h : Branch P Q H z 40 2 3 28 8 4 1 4 3 k)
    (w : Normal P Q 2 3 A b) (he : A+b = 40) :
    ∃ U V : Plane K, ∃ f W : Polynomial K, ∃ J : K, Principal 4 3 8 k 8 U V f W J ∧
      CornerBound (dir 1 5) U 8 16 := by
  have h₁ := h.height_le w
  have h₂ := h.slope_le w
  have hz := h.col_zero
  rw [show A = 32 by omega,show b = 8 by omega] at w
  exact principal h w rfl (by omega) (by decide) (by decide)

theorem four (h : Branch P Q H z 40 2 3 28 8 4 1 4 3 4)
    (w : Normal P Q 2 3 A b) (he : A+b = 40) : False := by
  obtain ⟨U,V,f,W,J,g,hp⟩ := input h w he
  obtain ⟨B,R,hr,hb,hw⟩ := g.poly.jet g.pos (by decide : 0 < 40)
  have hd := g.degree (by decide) (by decide) hp
  have hh : entry R 5 (2*8-1) = 0 :=
    (hw 5 (by decide)).trans (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  apply HundredEight.Four.no_four_of g.toColumn
  exact g.toColumn.focus hr hb (by decide) (by decide) (by decide) (by decide : 5 < 2*4)
    (by decide) hh (by intro j hj hj'; interval_cases j <;> decide +kernel)

theorem seven (h : Branch P Q H z 40 2 3 28 8 4 1 4 3 7)
    (w : Normal P Q 2 3 A b) (he : A+b = 40) : False := by
  obtain ⟨U,V,f,W,J,g,hp⟩ := input h w he
  obtain ⟨B,R,hr,hb,hw⟩ := g.poly.jet g.pos (by decide : 0 < 32)
  have hd := g.degree (by decide) (by decide) hp
  have hh : W.coeff 4 ≠ 0 := by
    intro hz
    apply Seven.no_vanish g.toColumn
    exact g.toColumn.focus hr hb (by decide) (by decide) (by decide) (by decide : 4 < 2*4)
      (by decide) ((hw 4 (by decide)).trans hz) (by intro j hj hj'; omega)
  have hn : W ≠ 0 := fun hz => hh (by rw [hz,Polynomial.coeff_zero])
  have hd' := le_antisymm hd (Polynomial.le_natDegree_of_ne_zero hh)
  obtain ⟨P',Q',g',h₁⟩ := g.lower hn hd' (l := 5) hp
  have h₂ := (Seven.outer g'.toColumn).1.right (by decide) (by decide) g'.origin
    g'.pos h₁ g'.poly.height
  obtain ⟨_,_,_,hf⟩ := Seven.frame_of g'.toColumn h₁ h₂
  exact hf.impossible

end J2.OneTwenty
