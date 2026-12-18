module

public import J2.Horiz360.Light
public import J2.CommonRow.Horizontal
public import J2.ThreeSixes.Exterior

/-! # An order-five horizontal root forces an even common index -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open CommonRow Opposite Sieve

theorem fifth_site (h : Horizontal P Q T 2 3 100 20)
    (hc : Centered P Q 2 3 100 20 90) :
    ∃ a : K, (row T).rootMultiplicity a = 5 := by
  obtain ⟨_,_,M,B,u,v,D,c,k,path,g,he,hm⟩ :=
    h.routed (t := 0) (by rw [h.order_zero hc]; decide)
      (lo := 360) (hi := 360) (by decide) (by decide)
  have hx : track 2 3 100 20 M B u v D c k path (masses (row T)) ∈ afterNine 360 360 := by
    refine List.mem_filter.mpr ⟨g.remaining_mem hm,?_⟩
    rw [Bool.not_eq_true',← Bool.not_eq_true]
    intro hn
    simp only [Track.nine,track,Nat.add_sub_cancel] at hn
    exact nine_excludes g.centered.toNormal hn
  have ha : (afterNine 360 360).all (fun w => decide
      (w.height = 20 → w.route.endpoint = 90 → 5 ∈ w.horizontal)) = true := by
    rw [to360]
    decide +kernel
  have hv : 5 ∈ masses (row T) :=
    of_decide_eq_true (List.all_eq_true.mp ha _ hx) rfl (he.trans (h.order_zero hc))
  obtain ⟨a,_,ha⟩ := (masses_mem _).mp hv
  exact ⟨a,ha⟩

theorem track113 (g : Routed P Q H z 2 3 100 20 90 20 5 1 10 4 6 ⟨90,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc : Centered P Q 2 3 100 20 90 := g.centered
  obtain ⟨w,hw⟩ := fifth_site h hc
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates g.toBranch
  have hz := (GD.unit_order g.col_ne (z^5)).trans g.col_order
  obtain ⟨i,he⟩ := index hf (z := z^5) (by rw [hz]; decide) (by rw [hz]; decide)
  obtain ⟨L,κ,ho,ht⟩ := g.positions
  have hm : ((Sieve.Edge.mk 90 20 5 1 10 4 6).corners 2 3).all (fun t =>
      t.2.sum == 18) = true := by decide +kernel
  have hh := beq_iff_eq.mp (List.all_eq_true.mp hm _ (g.corners ho ht))
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [(g.column_positions ho).order_zero,← masses_total,hh]
  have hj := ThreeSixes.force hf hz h₀ he
  have hd := he.horizontal_dvd h hc g.leading_left.bound g.leading_right.bound
    ha hb (by decide) rfl hf.degree (by decide) w
  rw [hw,hj] at hd
  exact absurd hd (by decide)

end J2.Horiz360
