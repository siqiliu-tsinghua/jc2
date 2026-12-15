module

public import J2.CommonRow.Horizontal
public import J2.TwoFiftyTwo.Twenty.Split

/-! # The twentyfold branch with two horizontal roots of order six -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] {P Q H T : Plane K} {f : K[X]}
    {z α β : K} {g M A B r s u v a d e k D n i j : ℕ}

variable [IsAlgClosed K]

theorem seven_index (h : Face 2 3 12 2 24 P Q f α) (hz : f.rootMultiplicity z = 20)
    (hi : Index 2 3 12 58 P Q f i) : i = 51 := by
  have hh := h.chart hz (by decide)
  obtain ⟨V,L,t,c,s,ho,hl⟩ := TwoFiftyTwo.Twenty.resolve hh
  obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho
    (show 7 ∈ Opposite.masses L by simp [hl])
  have he := hi.exact_of_split hz .refl hh t c s (w := w) (by rw [hw]; decide)
    (by rw [hw]; decide) (by rw [hw]; decide)
  omega

/-- The two light roots of order six rule out index 51 on the main edge. -/
theorem twentyFourth (g : Routed P Q H z 2 3 72 24 60 24 3 1 12 2 20
    ⟨60,6,[]⟩) : False := by

  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc : Centered P Q 2 3 72 24 60 := g.centered
  have hi : Inherited (translateX 0 P) 2 3 1 6 := by
    simpa only [translateX,map_zero,add_zero,subst_id,show denominator 12 2 = 6 by decide] using g.toBranch.inherit_step
  have hh := hi.centred (by decide) h (by rw [h.order_zero hc]; decide)
  rw [h.order_zero hc,show Sieve.centredRows 72 24 60 6 = [[60,6,6]] by decide +kernel,
    List.mem_singleton] at hh
  obtain ⟨w,_,hw⟩ := (Opposite.masses_mem _).mp (show 6 ∈ Opposite.masses (row T) by simp [hh])
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  have hz := (GD.unit_order g.col_ne (z^3)).trans g.col_order
  obtain ⟨i,he⟩ := index hf (z := z^3) (by rw [hz]; decide) (by rw [hz]; decide)
  have hj := seven_index hf hz he
  have hd := he.horizontal_dvd h hc g.leading_left.bound g.leading_right.bound
    ha hb (by decide) rfl hf.degree (by decide) w
  rw [hw,hj] at hd
  exact absurd hd (by decide)

end J2.CommonRow
