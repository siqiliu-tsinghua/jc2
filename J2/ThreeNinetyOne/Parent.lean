module

public import J2.Small360.Frame
public import J2.CommonRow.Descendants
public import J2.UnitGap.Input

/-! # The inner simple root forces the common index 42 on the side of slope six -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne
open Polynomial Residue Poles Small360 Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem parentIndex (h : Face 2 3 10 5 20 P Q f J) (h₀ : f.rootMultiplicity 0 = 5)
    (o : Origin P Q 10 5 5 1 1) : Index 2 3 10 (5*10-5) P Q f 42 := by
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by omega) (by omega)
  obtain ⟨H,s⟩ := o.chart.split o.tie o.cut (by decide)
  obtain ⟨u,hu,hs⟩ := split_power s
  have hn := s.col_ne (by decide)
  have ho := o.order
  rw [hs,order_square hu hn] at ho
  have path : Shifts 2 3 5 5 (center (0:K) P) (center (0:K) Q) P Q := by
    simp only [center,map_zero,add_zero,subst_id]
    exact .refl
  have he := hi.exact_of_split h₀ path o.chart o.tie o.cut s (w := 0)
    (by omega) (by omega) (by rw [show (col H).rootMultiplicity 0 = 1 by omega]; decide)
  have hx : i = 42 := by omega
  exact hx ▸ hi

set_option maxHeartbeats 1500000 in
theorem noLarge (h : Face 2 3 10 5 20 P Q f J) (h₀ : f.rootMultiplicity 0 = 5)
    (o : Origin P Q 10 5 5 1 1) (hw : f.rootMultiplicity w = i) (hi : i = 10 ∨ i = 15) :
    False := by
  have hI := parentIndex h h₀ o
  have hp : Parent (center w P) 2 10 5 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq h₀) w
  have ha := hI.admissible hw (h.chart hw (by omega)) hp 1
  rcases hi with rfl|rfl <;> exact absurd ha (by decide +kernel)

theorem large {k : ℕ} {m : List ℕ} (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 k
    ⟨110,10,[(⟨110,20,6,1,10⟩,m)]⟩) (hk : k = 2 ∨ k = 3)
    (hi : i = 10 ∨ i = 15) (hm : i ∈ m) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,t,s,_,ht⟩ := UnitGap.point legs.head hm
  have he : 20 = 5+1*l := s.rise
  have hl : l = 15 := by omega
  subst l
  change PositiveSide P Q T 2 3 130 110 20 20 5 6 1 15 10 5 at s
  obtain ⟨α,β,J,hα,_,p⟩ := s.coordinates
  obtain ⟨hz,h'⟩ := initial g hk
  have u : Cut 2 3 10 5 5 1 1 (5*1) (4*1) := by constructor <;> decide
  have o := connect g.toBranch s p hα rfl u (by decide) (by decide) hz h'
  exact noLarge p ((GD.unit_order s.col_ne _).trans s.col_zero) o
    ((GD.unit_order s.col_ne t).trans ht) hi

theorem track2 (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 2
    ⟨110,10,[(⟨110,20,6,1,10⟩,[10, 5])]⟩) : False :=
  large g (by decide) (i := 10) (by decide) (by decide)

theorem track3 (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 2
    ⟨110,10,[(⟨110,20,6,1,10⟩,[15])]⟩) : False :=
  large g (by decide) (i := 15) (by decide) (by decide)

theorem track5 (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 3
    ⟨110,10,[(⟨110,20,6,1,10⟩,[10, 5])]⟩) : False :=
  large g (by decide) (i := 10) (by decide) (by decide)

theorem track6 (g : Routed P Q H z 2 3 110 20 20 5 5 1 5 4 3
    ⟨110,10,[(⟨110,20,6,1,10⟩,[15])]⟩) : False :=
  large g (by decide) (i := 15) (by decide) (by decide)

end J2.ThreeNinetyOne
