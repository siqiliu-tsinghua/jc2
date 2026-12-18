module

public import J2.High360.Indices
public import J2.High360.Splits

/-! # The branch with one root of multiplicity eighteen -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

theorem track83 (g : Routed P Q H z 2 3 96 24 72 24 4 1 24 3 18
    ⟨72,8,[]⟩) : False := by
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,h,e25,e26,e73⟩ := indices g.toBranch t (t.only_center g.centered (by decide))
  obtain ⟨x,_,hx,_⟩ := Cover.orbit g.toBranch
  exact extract h (hx x rfl) e25 e26 e73

end J2.High360
