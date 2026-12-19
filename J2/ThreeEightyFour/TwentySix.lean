module

public import J2.ThreeEightyFour.ThirdLift

/-! # The two columns with quadruple roots and a single threefold orbit at each split -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track26 (g : Routed P Q H z 2 3 96 32 96 32 16 5 32 11 4 ⟨96,32,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨w,_,hw,hq⟩ := Cover.orbit h
  have hz := hw w rfl
  obtain ⟨a,b,J,_,_,t⟩ := Cover.face_coordinates h
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  obtain ⟨j,hj⟩ := CommonRow.index t (z := 0) hp (by omega)
  have hh := hj.mem t (l := [(GD.unitLeading (col H)).rootMultiplicity 0,4])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨w,hz⟩) 2
  have ht : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    by_contra hn
    rw [show (GD.unitLeading (col H)).rootMultiplicity 0 = 1 by omega,
      show candidates 2 2 3 32 11 [1,4] = [] by decide +kernel] at hh
    contradiction
  rw [ht,show candidates 2 2 3 32 11 [2,4] = [80] by decide +kernel,List.mem_singleton] at hh
  subst j
  have he : Exterior 2 3 32 11 32 80 1 _ _ _ J :=
    ⟨t,hj,rfl,by decide,⟨0,hp,by omega⟩,by intro j _ hc _;omega⟩
  have hu := (Cover.level (u := 16) (v := 5) (B := 32) (D := 32) (γ := 21) rfl rfl
    h.degrees.left h.leading_left.bound).C_mul a
  obtain ⟨U,V,u,_,hp,_⟩ := he.lower (fun _ _ => True) (by intros;trivial) trivial (by decide) hu
  apply Sixteenths.ColumnAt.conflict (m := 8) (.inr rfl) u ht hz _ hp
  intro v
  by_cases h₀ : v = 0
  · rw [h₀,ht];decide
  by_cases hv : v^5 = w^5
  · exact (hw v hv).le
  have := hq v h₀ hv
  omega

set_option maxHeartbeats 1200000 in
theorem track28 (g : Routed P Q H z 2 3 112 16 112 16 8 1 16 7 4 ⟨112,16,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨w,_,hw,_⟩ := Cover.orbit h
  have hz := hw w rfl
  obtain ⟨U,V,J,u,hp,_,h₀⟩ := Sixteenths.reduce (i := 40) h hz
    (by decide +kernel) (by decide +kernel)
  apply Sixteenths.ColumnAt.conflict (m := 4) (.inl rfl) u h₀ hz _ hp
  intro v
  have ht := u.index.mem u.toFace (l := [2,(GD.unitLeading (col H)).rootMultiplicity v])
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro _ (rfl|rfl)
        · exact ⟨0,h₀⟩
        · exact ⟨v,rfl⟩) 2
  have hd := (order_le_degree _ v).trans u.degree.le
  have hh : ∀ k : Fin 17, 40 ∈ candidates 2 2 3 16 7 [2,k.val] → k.val ≤ 4 := by
    decide +kernel
  exact hh ⟨_,Nat.lt_succ_of_le hd⟩ ht

end J2.ThreeEightyFour
