module

public import J2.Seven360.Cubic.Fifteen
public import J2.Seven360.Cubic.Six

/-! # Excluding the full cubic-root crossing of degree 360 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

theorem track50 (g : Routed P Q H z 3 5 54 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩) : False := by
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,h,hs,hw⟩ := Cubic.series g.toBranch (t.minimal.horizontal t.left)
    (t.minimal.horizontal_right t.right)
  have he := Cubic.simple g.toBranch (by omega) rfl
  have hr := (GD.unit_order g.col_ne _).trans g.col_order
  have hl := Cubic.fiveLow t (t.order_zero g.centered) h he hs
  have hx : ∀ {R : Plane K} {L : K[X]}, Top (axis 1) P 54 → Fraction P Q 54 L R →
      L*slice P 54 ≠ 0 → slice R 53 ≠ 0 ∧
        (L*slice P 54).rootMultiplicity 0 ≤ (slice R 53).rootMultiplicity 0+3 := by
    intro R L _ r hd
    obtain ⟨_,_,p,q⟩ := hw r
    exact Cubic.sharp h he hr hl p q hd
  obtain ⟨_,_,_,h',hp,hq,_⟩ := g.toBranch.sharp_box g.centered (by decide) rfl hx
  exact Cubic.boxed h' he hr hp hq h hl

end J2.Seven360
