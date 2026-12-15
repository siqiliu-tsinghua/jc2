module

public import J2.TwoHundred.Division
public import J2.Cluster.Forced
public import J2.Cluster.Normalized
public import J2.Cover.Orbit

/-! # The fourfold centre of the half slope at degree 288 -/

@[expose] public section
noncomputable section
namespace J2.SixSplit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}
    {α β δ b₀ t : K} {L : K[X]}

open Opposite

/-- A simple nonzero root forces index one for the central child.
The inherited parity lattice then forces slope 13/3. -/
theorem four (h : Chart P Q 3 4 12 5 6) (t : Tie P Q 3 4 6 1 2)
    (c : Cut 3 4 12 5 6 1 2 18 9) (s : Split P Q H 3 4 6 1 2)
    (hz : (col H).rootMultiplicity 0 = 4) (ho : Orbits (GD.unitLeading (col H)) L 2 4)
    (hl : masses L = [1]) (hv : Value Q (P^2) 24 400 26 0) : False := by
  obtain ⟨hm,hd,⟨α,ha,hp⟩,β,hβ,hq⟩ := s.normalized t
  obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho (show 1 ∈ masses L by simp [hl])
  have hn : Parent (center 0 (focus 1 2 18 P)) 3 18 1 := by
    refine Cluster.index (l := [1]) hm.ne_zero (by decide) ha 0 ?_ ?_
    · rw [border_center,hp,mul_comp,C_comp,pow_comp]
    intro i hi
    rw [List.mem_singleton.mp hi]
    exact ⟨w,(GD.unit_order (s.col_ne t.bp) w).trans hw⟩
  have h' := h.child t c s 0 hz (by decide)
  obtain ⟨U,V,path,g,ht⟩ := h'.forced_grid hn ((grid_one _).zero_child t.first)
    ((grid_one _).zero_child t.second) (by decide +kernel)
    (by decide : Nat.Coprime 13 3) (by decide)
  obtain ⟨B,R,hr,he⟩ := hv.next_power (by decide) t.ap t.bp t.first t.second
    (j := 39) (M := 400) rfl (by decide)
  have hb := hr.border_of_degree (by decide) (hm.pow 4)
    (by rw [natDegree_pow,hd]) hβ hq
  have h₀ : (border B).rootMultiplicity 0 = 16 := by
    rw [hb,order_pow hm.ne_zero,GD.unit_order (s.col_ne t.bp),hz]
  have hu := hr.select_power h₀ (by decide) (by decide) (i := 39) (by decide)
    ((h.focus_source t c).swap.power 2) (by
      intro y hy _
      have hh := Cover.two_orders hr.monic.border_ne hy
      rw [h₀,hr.monic.border_degree] at hh
      norm_num
      constructor <;> omega)
  rw [he,map_pow] at hu
  exact TwoHundred.terminal_zero g ht rfl rfl (hu.power_path (by decide) path) (by decide)

end J2.SixSplit
