module

public import J2.Quint375.Parent
public import J2.Poles.Return
public import J2.Residue.SwitchedDelay
public import J2.TwoTwentyFour.Second
public import J2.Poles.Gather
public import J2.Path.Apply
public import J2.OneFifty.Endgame

/-! # A cubic test vanishing at the axis and tangent to the central root -/

@[expose] public section
noncomputable section
namespace J2.Quint375
open Polynomial Residue Poles
open scoped Classical

open Cluster TwoTwentyFour.Second
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V H : Plane K} {f : Polynomial K} {u J z a : K}

omit [CharZero K] in
theorem transferred (h : Data 4 5 15 4 15 1 U V R f J)
    (hp : Bound (inward 5 1) P (-60)) (hq : Bound (inward 5 1) Q (-75))
    (back : Returns P Q U V) (h₀ : f.rootMultiplicity 0 = 3)
    (hz : z ≠ 0) (hk : f.rootMultiplicity z = 12) (a : K) :
    Value (center z U) (outer z a*center z V) 48 600 20 0 := by
  let G := y K*(linear z a)^2
  obtain ⟨W,t,he⟩ := Data.diagonal_test h.table.monic (by decide) h.table.first h.table.second
    (G := G) (k := 3) ((bound_y K (dir 1 1)).mul ((linear_bound z a).pow 2))
    (i := 20) (N := 600) (by decide)
  have ht : f.IsRoot 0 := (rootMultiplicity_pos h.monic.ne_zero).mp (by omega)
  obtain ⟨p,hp₀,hs⟩ := back
  have vanish : ∀ v : K, Value U (G*V) 12 600 20 v → v = 0 := by
    intro v hv
    have hu : Value P (subst (x K) (y K+along p) G*Q) 12 600 20 v := by
      simpa only [pow_one] using hs (n := 1) (l := 1) (G := G) (by decide : 0 < 12)
        (by simpa only [pow_one] using hv)
    have hd : x K^76 ∣ zoom 5 1 (subst (x K) (y K+along p) G*Q) := by
      have hh : x K^1 ∣ zoom 5 1 (subst (x K) (y K+along p) G) := by
        apply zoom_at_zero _ (by decide) (by decide)
        simp [G,border_along,hp₀]
      rw [map_mul,zoom_eq (m := 75) hq,show x K^76 = x K^1*x K^75 by ring]
      exact mul_dvd_mul hh (dvd_mul_right _ _)
    by_contra he'
    have := hu.zoom_min he' (by decide) (by decide : 0 < 5) (by decide : 0 < 1) hp hd (by decide)
    omega
  obtain ⟨b,he',ht'⟩ := t.gather h.first h.monic h.degree ht (by decide)
    (i := 20) (by decide) (xs := [z]) (by simp [hz.symm])
    (by intro w hw; rw [List.mem_singleton.mp hw,hk]; decide)
    (by
      intro w hm hn v hv
      by_cases hw : w = 0
      · subst w
        rw [h₀] at hv
        exact vanish v (by simpa [center] using hv)
      have hv' := three_orders h.monic.ne_zero hw (show w ≠ z by simpa using hn) hz.symm
      rw [h.degree,hk,h₀] at hv'
      omega)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he] at he'
  have he₀ : center z G = outer z a := by
    simp only [center,G,linear,outer,map_mul,map_pow,map_sub,subst_x,subst_y,subst_C]
    ring
  simpa only [hk,he',map_mul,he₀] using ht' z (by simp)

theorem exclude (g : Branch P Q H z 75 4 5 60 15 5 1 15 4 12) : False := by
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hm := g.corners ho hz
  rw [show (Sieve.Edge.mk 60 15 5 1 15 4 12).corners 4 5 = [(0,[12])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 12 := by rw [← Opposite.masses_total,hm.2]; rfl
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 3 := by
    rw [GD.unit_order g.col_ne,g.column_mass ho,hd]
  have hk : (GD.unitLeading (col H)).rootMultiplicity (z^5) = 12 := by
    rw [(g.column_positions ho).order (pow_ne_zero 5 g.root_ne),pow_one,hz]
  obtain ⟨a,b,R,J,h⟩ := Cover.full_coordinates g (γ := 6) rfl rfl
  obtain ⟨U,V,S,h',t⟩ := unit_preserving h (by decide) (by decide)
    (by omega) (by omega) (by decide)
  obtain ⟨G,hG,_⟩ := order_factor h'.monic.ne_zero (z^5)
  rw [hk] at hG
  have hz' := pow_ne_zero 5 g.root_ne
  exact twelve (h'.chart hk (by decide))
    (parent_of_order (by decide) h'.monic.ne_zero h'.first (w := 0) (by rw [h₀]) _)
    (centered_top h'.first hG) (centered_top h'.second hG) hz'
    (transferred h' (Cover.original_bound g.leading_left.bound a)
      (Cover.original_bound g.leading_right.bound b) t h₀ hz' hk)

end J2.Quint375
