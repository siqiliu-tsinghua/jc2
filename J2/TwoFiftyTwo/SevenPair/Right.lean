module

public import J2.TwoFiftyTwo.SevenPair.Options
public import J2.Residue.QuadraticTest

/-! # Silence of the weighted residue at the second sevenfold root -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.SevenPair
open Polynomial Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K} {w : K}

theorem right (h : Chart (center w P) (center w Q) 2 3 28 6 7) (hw : w ≠ 0) :
    ∃ G : Plane K, Bound (dir 1 2) G 2 ∧ (border G).eval 0 = 1 ∧
      ∀ v, Value (center w P) (center w (G*Q)) 14 512 33 v → v = 0 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  obtain ⟨α,F,ht⟩ := path.drift
  obtain ⟨ha,hb,_⟩ := options hl
  obtain ⟨G,hg,hg₀,hd⟩ := quadratic_test hw α F ha
  refine ⟨G,hg,hg₀,?_⟩
  intro v hv
  have := t.bp
  by_cases hcut : 30*b < 8*a
  · exact ht.early hv (by decide) t.ap t.bp t.first t.second hd (by omega) (by omega)
  obtain ⟨W,hW⟩ := hd
  have hi : b*30 = (b*30-a*8)+a*8 := by omega
  exact delayed g t u s ho hl hi (G := W) (ht.descend hv (by decide) t.ap t.bp
    t.first t.second hW (j := b*30-a*8) (L := 128) (by omega) (by omega))

end J2.TwoFiftyTwo.SevenPair
