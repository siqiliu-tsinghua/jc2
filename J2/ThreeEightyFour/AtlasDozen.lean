module

public import J2.ThreeEightyFour.AtlasMoment
import J2.Residue.HalfZero
import J2.Poles.SparseGap
import J2.Poles.TwoContributors
import J2.Poles.NestedSplit
import J2.Residue.ScaleZero
import J2.Residue.ReadZoom
import J2.Residue.Shifts
import J2.Cover.Orbit

/-! # The conjugate twelves with an elevenfold child -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

theorem eleven (h : Face 2 3 4 2 12 P Q f J) (hz : f.rootMultiplicity z = 11)
    (h0 : AtIndex P Q 24 512 4 0) : False := by
  classical
  obtain ⟨g,hs,hw⟩ := h0.root_sum (r := 2) (m := 12) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have hv := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hz] at hv
  have he : g z = 0 := by
    rw [← hs]
    symm
    refine Finset.sum_eq_single z ?_ ?_
    · intro w h₁ h₂
      have h₃ := (GD.root_mem h.monic.ne_zero).mp h₁
      have hv' := hw w ((rootMultiplicity_pos h.monic.ne_zero).mp h₃)
      have ht := Cover.two_orders h.monic.ne_zero h₂
      rw [h.degree,hz] at ht
      exact h.light_through (l := 1) (n := 4) h₃ (by omega)
        (by decide) (by decide) (by decide) le_rfl hv'
    · exact fun hn => (hn ((GD.root_mem h.monic.ne_zero).mpr (by omega))).elim
  rw [he] at hv
  obtain ⟨_,_,path,h',t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 1 3) rfl
  refine h'.no_sparse_gap t (d := 1) rfl (by decide) rfl (l := 7)
    (by decide) (by decide) (by decide) ?_ rfl (by decide) (hv.shifts (by decide) path)
  intro j hj hk
  interval_cases j <;> decide

theorem dozen (g : Chart P Q 2 3 40 5 12) (hv : Value P Q 24 1024 43 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := g.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u ht s hm
  rw [dozen_list] at hl
  have hc : a = 3 ∧ b = 1 ∧ d = 4 ∧ e = 2 ∧
      ((col H).rootMultiplicity 0 = 11 ∨ 11 ∈ Opposite.masses L) := by
    simp only [dozenList,List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,_⟩|⟨rfl,rfl,rfl,rfl,_,h₁⟩|⟨rfl,rfl,rfl,rfl,_,h₁⟩
    · exact ⟨rfl,rfl,rfl,rfl,.inl h₀⟩
    · simp [h₁]
    · simp [h₁]
  obtain ⟨rfl,rfl,rfl,rfl,hz⟩ := hc
  obtain ⟨z,hw⟩ : ∃ z, (col H).rootMultiplicity z = 11 := by
    rcases hz with h₀|hz
    · exact ⟨0,h₀⟩
    obtain ⟨z,_,hw⟩ := Cluster.realize (s.col_ne t.bp) ho hz
    exact ⟨z,hw⟩
  obtain ⟨α,β,J,hα,_,h⟩ := normalized_child g t u s
  have h1 := hv.shifts (by decide) path
  have hx := h1.zoom_to (by decide) t.ap t.bp t.first
      (zoom_eq (m := 108) t.second) (j := 4) (M := 512) rfl (by decide)
  exact eleven h ((GD.unit_order (s.col_ne t.bp) z).trans hw) (hx.scale_zero hα β)

theorem no_pair (g : Fork P Q U V H L ⟨1,2,40,5,0,[12]⟩)
    (hv : Value P Q 48 2048 34 0) : False := by
  have h' : Value U (V^1) 48 2048 34 0 := by rw [pow_one]; exact hv.shifts (by decide) g.path
  obtain ⟨W,R,hc,hw⟩ := g.chart.half_zero (l := 12) g.tie g.cut g.split g.orbits g.orders h'
    (by decide) (by decide) (j := 43) (M := 1024) (by decide) (by decide) rfl (by decide)
  rw [pow_one] at hw
  exact dozen hc hw

end J2.ThreeEightyFour.Atlas
