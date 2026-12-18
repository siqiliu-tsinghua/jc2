module

public import J2.Twelve378.Moment
public import J2.TwoTen.Nine.Expansion
public import J2.Residue.RootSum
public import J2.Poles.SimpleSquare
public import J2.Cluster.Forced

/-! # The nonzero fifth coefficient at the ninefold descendant -/

@[expose] public section
noncomputable section
namespace J2.Twelve378
open Polynomial Poles Residue
open scoped Classical

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H U V R : Plane K} {f g L : K[X]}
    {a b z t u v J α β : K} {i j k l e m n N : ℕ}

private theorem quiet (h : Face 2 3 6 8 12 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z Q) 2 160 5 v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 11 2) rfl
  exact (hv.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide)

private theorem active (h : Face 2 3 6 8 12 P Q f J) (hz : f.rootMultiplicity 0 = 9)
    (hv : Value (center 0 P) (center 0 Q) 18 160 5 0) : False := by
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,path,g,t⟩ := hc.forced_grid
    (parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq hz) 0) (grid_one _) (grid_one _)
    (by decide +kernel) (by decide : Nat.Coprime 1 2) rfl
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [hz] at hF
  have he := t.endForm g path h.first h.second (h.centered 0) hF (d := 3) rfl (by decide) rfl
  obtain ⟨T,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) he.da
  exact TwoTen.Nine.fifth he (by norm_num [h.jn]) hd hdiv (hr.trans (zero_mul _))

theorem Opening.nine (s : Opening P Q U V H L 10 3 8 9) (hv : Value P Q 24 384 45 0) :
    False := by
  obtain ⟨α,β,J,h,hv⟩ := s.child hv (n := 5) rfl
  obtain ⟨w,hs,hw⟩ := AtIndex.root_sum (r := 2) (m := 12) hv (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hz := s.orbits.order_zero
  have hz' := (GD.root_mem h.monic.ne_zero).mpr (by rw [hz]; decide)
  rw [Finset.sum_eq_single_of_mem 0 hz'] at hs
  · have hh := hw 0 ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [hz]; decide))
    rw [hs,hz] at hh
    exact active h hz hh
  intro z hm hn
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have hd : L.natDegree = 1 := by rw [← Opposite.masses_total,s.mass]; rfl
  have ht := (s.orbits.order hn).trans_le (order_le_degree _ _)
  have hh := hw z ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  have he : (GD.unitLeading (col H)).rootMultiplicity z = 1 := by omega
  rw [he] at hh
  exact quiet h he hh

end J2.Twelve378
