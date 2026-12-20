module

public import J2.Small360.Connect

/-! # Two impossibilities from the ratio test alone -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J : K} {f L : K[X]}
    {a b d e k m n i v M B D c r s : ℕ}
variable [CharZero K] [IsAlgClosed K]

theorem Origin.five (h : Origin P Q D c m a v) (hp : Position D c)
    (g : Chart (center z P) (center z Q) 2 3 D c 5) :
    ∃ U V H L b d e,
      Shifts 2 3 c 5 (center z P) (center z Q) U V ∧
      Chart U V 2 3 D c 5 ∧ Tie U V 2 3 5 b 1 ∧ Cut 2 3 D c 5 b 1 d e ∧
      Split U V H 2 3 5 b 1 ∧ (∀ z : K, (col H).rootMultiplicity z ≠ 5) ∧
      Orbits (GD.unitLeading (col H)) L 1 ((col H).rootMultiplicity 0) ∧
      (⟨b,1,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ live 2 3 D c 5 0 1 5 ∧
      (D = 20 ∧ c = 13 ∧ b = 1 ∧ d = 15 ∧ e = 12 ∨
       D = 45 ∧ c = 15 ∧ b = 7 ∧ d = 10 ∧ e = 8 ∨
       D = 10 ∧ c = 5 ∧ b = 1 ∧ d = 5 ∧ e = 4) := by
  obtain ⟨U,V,b,i,d,e,path,h',w,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (h'.gridEnd w u he (grid_one _) (grid_one _)) hp.grid
  obtain ⟨L,ho,hl⟩ := Cluster.split h' h'.parent_index (grid_one _) (grid_one _) w u ht s hm
  have hw := h.select hp g path h' w u s hm hl
  have hi : i = 1 := by omega
  subst i
  exact ⟨U,V,H,L,b,d,e,path,h',w,u,s,hm,ho,hl,by omega⟩

theorem unequal (g : Routed P Q H z 2 3 100 20 45 10 5 1 5 4 k
    ⟨100,20,[(⟨100,20,11,2,20⟩,[5])]⟩) (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨_,_,h⟩ := g.legs
  obtain ⟨T,l,t,s,_,ht⟩ := UnitGap.point h.head (i := 5) (by simp)
  have he : 20 = 10+2*l := s.rise
  have hl : l = 5 := by omega
  subst l
  change PositiveSide P Q T 2 3 120 100 20 45 10 11 2 5 20 9 at s
  obtain ⟨α,β,J,ha,_,p⟩ := s.coordinates
  obtain ⟨hz,hh,_⟩ := UnitGap.small g hk
  have hw := connect (a := 1) g.toBranch s p ha rfl (by constructor <;> decide)
    (by decide) (by decide) hz hh
  have hg := p.chart (z := t) ((GD.unit_order s.col_ne _).trans ht) (by decide)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he'⟩ := hw.five (.inl ⟨rfl,rfl⟩) hg
  omega

theorem track42 (g : Routed P Q H z 2 3 100 20 45 10 5 1 5 4 2
    ⟨100,20,[(⟨100,20,11,2,20⟩,[5])]⟩) : False := by
  exact unequal g (.inl rfl)

theorem track43 (g : Routed P Q H z 2 3 100 20 45 10 5 1 5 4 3
    ⟨100,20,[(⟨100,20,11,2,20⟩,[5])]⟩) : False := by
  exact unequal g (.inr rfl)

end J2.Small360
