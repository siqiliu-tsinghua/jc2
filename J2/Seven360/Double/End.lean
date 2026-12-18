module

public import J2.Seven360.Double.Relations

/-! # Excluding all five horizontal profiles with center 76 of degree 100 -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

theorem track85 (g : Double.Route P Q H z) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := Double.normalize g
  obtain ⟨_,_,_,_,_,t⟩ := Double.assemble h
  obtain ⟨_,_,_,_,_,hd,h₁,h₂,p⟩ := t.relations
  exact Double.angular_contradiction h₁ h₂
    (p.finish t.outer t.left.nz t.zero t.away hd)

theorem track86 (g : Double.Route P Q H z) : False := track85 g
theorem track87 (g : Double.Route P Q H z) : False := track85 g
theorem track88 (g : Double.Route P Q H z) : False := track85 g
theorem track89 (g : Double.Route P Q H z) : False := track85 g

end J2.Seven360
