module

public import J2.ThreeEightyFour.Table
public import J2.ThreeEightyFour.SplitEight
public import J2.Residue.LevelZero
public import J2.Path.SideOrbits
public import J2.Cover.Masses

/-! # The two contributions at index 28 on the (4, 8) branch -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Poles Residue CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem Half.exclude (h : Exterior 3 4 24 8 12 150 2 P Q f J)
    (hp : Level (dir 1 2) P 36) (hq : Level (dir 1 2) Q 48)
    (hs : ([0,z] : List K).Nodup) (h₀ : f.rootMultiplicity 0 = 4)
    (hz : f.rootMultiplicity z = 8) : False := by
  have hd : (border P).natDegree = 36 := by rw [h.first,natDegree_pow,h.degree]
  have hn : border P ≠ 0 := by rw [h.first]; exact pow_ne_zero _ h.monic.ne_zero
  have hv : AtIndex P Q 36 400 28 0 :=
    above_level hp hq hn hd (by decide) (by decide) (by decide)
  have hl : ∀ a ∈ [0,z], 0 < f.rootMultiplicity a := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> omega
  obtain ⟨v,he,hv'⟩ := hv.all_roots (c := 1) (r := 3) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide) hs hl (by simp [h₀,hz])
  have h₁ := hv' 0 (by simp)
  have h₂ := hv' z (by simp)
  rw [h₀] at h₁
  rw [hz] at h₂
  have hv₀ := fourth h h₀ h₁
  simp [hv₀] at he
  rw [he] at h₂
  exact eighth h h₀ hz h₂

theorem track2 (g : Routed P Q H z 3 4 84 12 12 4 4 1 4 3 3 ⟨84,12,[(⟨84,12,9,1,12⟩,[8])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨R,l,L,s,ho,hl⟩ := hh.head.orbits
  obtain ⟨U,V,J,h,_,hp,hq⟩ := Quartets.input g.toBranch s
  obtain ⟨xs,hn,hd,ho',_⟩ := Cover.large ho 0
  rw [hl] at hd
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hd
  apply Half.exclude h hp hq hn ho.order_zero
  simpa [hl] using (ho' a (by simp)).1

end J2.ThreeEightyFour
