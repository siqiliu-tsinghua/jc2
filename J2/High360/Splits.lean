module

public import J2.Eighteen.Directions
public import J2.Residue.Two
public import J2.Residue.Select

/-! # Three simultaneous vanishings eliminate every chart of multiplicity eighteen -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
open Cluster Opposite

theorem no_split (h : Chart P Q 2 3 24 3 18)
    (v25 : Value P Q 36 300 25 0) (v26 : Value P Q 36 300 26 0)
    (v73 : Value Q (P^3) 54 800 73 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hn⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hn
  rw [Eighteen.choices] at hL
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hL
  have h25 := v25.shifts (by decide) path
  have h26 := v26.shifts (by decide) path
  have h73 := v73.power_path (by decide) path
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,_,hl⟩|
    ⟨rfl,rfl,rfl,rfl,_,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,_⟩
  · exact Eighteen.integral g t u s h₀ h25
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 17 ∈ masses L by simp [hl])
    exact Eighteen.integral g t u s hx h25
  · obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho (show 17 ∈ masses L by simp [hl])
    exact Eighteen.integral g t u s hx h25
  · obtain ⟨x,hx,hx'⟩ := Cluster.realize (s.col_ne t.bp) ho (show 9 ∈ masses L by simp [hl])
    exact Eighteen.half g t u s hx hx' h26
  · rw [h₀] at ho
    exact Eighteen.quarter g t u s ho hl h73
  exact Eighteen.thirteen g t u s h₀ h25

theorem extract (h : Face 2 3 24 3 24 P Q f J) (ho : f.rootMultiplicity z = 18)
    (v25 : AtIndex P Q 48 300 25 0) (v26 : AtIndex P Q 48 300 26 0)
    (v73 : AtIndex Q (P^3) 72 800 73 0) : False := by
  have hl (t : K) (ht : t ≠ z) : f.rootMultiplicity t ≤ 6 := by
    have := Cover.two_orders h.monic.ne_zero ht
    rw [ho,h.degree] at this
    omega
  have hs {i : ℕ} (hi : i = 25 ∨ i = 26) (v : AtIndex P Q 48 300 i 0) :
      Value (center z P) (center z Q) 36 300 i 0 := by
    obtain ⟨B,W,hW,he⟩ := v
    have hb := hW.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
      one_ne_zero (by rw [map_one,one_mul,h.first])
    rw [← he]
    apply hW.select _ (by decide) (by decide) _ h.source
    · intro t ht _
      rw [hb,order_pow h.monic.ne_zero]
      have := hl t ht
      rcases hi with rfl|rfl <;> norm_num <;> omega
    · rw [hb,order_pow h.monic.ne_zero,ho]
    · omega
  apply no_split (h.chart ho (by decide)) (hs (.inl rfl) v25) (hs (.inr rfl) v26)
  obtain ⟨B,W,hW,he⟩ := v73
  have hb := hW.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.second])
  rw [← he,← map_pow]
  apply hW.select_power _ (by decide) (by decide) (by decide) (h.source.swap.power 3)
  · intro t ht _
    rw [hb,order_pow h.monic.ne_zero]
    have := hl t ht
    norm_num
    omega
  rw [hb,order_pow h.monic.ne_zero,ho]

end J2.High360
