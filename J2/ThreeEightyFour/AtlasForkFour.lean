module

public import J2.ThreeEightyFour.AtlasPlaces
import J2.Cluster.Unique
import J2.Poles.NestedSplit
import J2.Sixfold.Shift

/-! # The fourfold parent splits into a triple and a single point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

theorem Stage.four (h : Stage P Q f L J [4,2]) (p : Places f L z v) :
    Tie (center z P) (center z Q) 2 3 4 1 1 ∧
      ∃ (α β j t d : K) (g : K[X]), α ≠ 0 ∧ β ≠ 0 ∧ g.rootMultiplicity t = 3 ∧
        g.rootMultiplicity d = 1 ∧ Face 2 3 4 6 4
          (MvPolynomial.C α*focus 1 1 8 (center z P))
          (MvPolynomial.C β*focus 1 1 12 (center z Q)) g j := by
  have hn : Parent (center z P) 2 8 2 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (by rw [p.light] :
      f.rootMultiplicity v ∣ 2) z
  obtain ⟨U,V,i,j,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ :=
    (h.chart p.heavy (by decide)).resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨A,ho,hl⟩ := Cluster.split g (transfer hn path.border_eq.1)
    (grid_one _) (grid_one _) t u ht s hm
  rw [four_list] at hl
  have hc : i = 1 ∧ j = 1 ∧ d = 4 ∧ e = 6 ∧
      ((col H).rootMultiplicity 0 = 3 ∨ 3 ∈ Opposite.masses A) ∧
      ((col H).rootMultiplicity 0 = 1 ∨ 1 ∈ Opposite.masses A) := by
    simp only [fourList,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩|⟨rfl,rfl,rfl,rfl,h₀,h₁⟩|⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ <;>
      simp [h₀,h₁]
  obtain ⟨rfl,rfl,rfl,rfl,hh,hl⟩ := hc
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t le_rfl
  have hh' (n : ℕ) (ht : (col H).rootMultiplicity 0 = n ∨ n ∈ Opposite.masses A) :
      ∃ z, (GD.unitLeading (col H)).rootMultiplicity z = n := by
    have hz := s.col_ne t.bp
    rcases ht with h₀|hp
    · exact ⟨0,(GD.unit_order hz 0).trans h₀⟩
    obtain ⟨z,_,hw⟩ := Cluster.realize hz ho hp
    exact ⟨z,(GD.unit_order hz z).trans hw⟩
  obtain ⟨a,ha⟩ := hh' 3 hh
  obtain ⟨b,hb⟩ := hh' 1 hl
  obtain ⟨α,β,j,hα,hβ,hj⟩ := normalized_child g t u s
  exact ⟨t,α,β,j,a,b,_,hα,hβ,ha,hb,hj⟩

theorem terminal_three (h : Face 2 3 4 6 4 P Q f J) (hz : f.rootMultiplicity z = 3) :
    Tie (center z P) (center z Q) 2 3 3 1 1 := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 1 1) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t le_rfl
  exact t

end J2.ThreeEightyFour.Atlas
