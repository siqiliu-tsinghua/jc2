module

public import J2.CommonRow.SideIndex
public import J2.PowerTrace.Side
public import J2.Sixfold.Shift
public import J2.Path.SideOrbits

/-! # The crossing fixes the common index and all five quartic splits -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

open CommonRow

theorem options :
    (live 3 4 20 13 4 0 1 4).filter (compatible 3 4 20 125) =
      [⟨1,1,16,12,3,[1]⟩,⟨1,1,16,12,1,[3]⟩,⟨1,1,16,12,0,[3,1]⟩] := by
  decide +kernel

theorem quartic (h : Face 3 4 20 13 20 P Q f J) (hi : Index 3 4 20 127 P Q f 125)
    (hz : f.rootMultiplicity z = 4) :
    ∃ H : Plane K, Tie (center z P) (center z Q) 3 4 4 1 1 ∧
      Cut 3 4 20 13 4 1 1 16 12 ∧ Split (center z P) (center z Q) H 3 4 4 1 1 ∧
      ∃ w, (unitLeading (col H)).rootMultiplicity w = 3 := by
  have hp : Parent (center z P) 3 20 4 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq hz) z
  obtain ⟨U,V,H,a,b,d,e,L,path,g,tie,c,s,ho,hl⟩ :=
    hi.choices hz (h.chart hz (by decide)) hp (by decide +kernel)
  rw [options] at hl
  simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
  rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ |
    ⟨rfl,rfl,rfl,rfl,h₀,hl⟩
  all_goals
    obtain ⟨rfl,rfl⟩ := Sixfold.same path tie le_rfl
    refine ⟨_,tie,c,s,?_⟩
  · exact ⟨0,ho.order_zero.trans h₀⟩
  all_goals
    obtain ⟨w,_,hw⟩ := Cluster.realize (s.col_ne tie.bp) ho
      (show 3 ∈ Opposite.masses L by simp [hl])
    exact ⟨w,(unit_order (s.col_ne tie.bp) w).trans hw⟩

theorem crossing (g : Routed P Q H z 3 4 80 20 12 4 4 1 4 3 3
    ⟨80,20,[(⟨80,20,17,4,20⟩,[4])]⟩)
    (s : PositiveSide P Q T 3 4 100 80 20 12 4 17 4 4 20 13)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Face 3 4 20 13 20 (MvPolynomial.C u*reindex (mixed 17 4) 60 1 P)
      (MvPolynomial.C v*reindex (mixed 17 4) 80 1 Q) (unitLeading (col T)) J) :
    Index 3 4 20 127 (MvPolynomial.C u*reindex (mixed 17 4) 60 1 P)
      (MvPolynomial.C v*reindex (mixed 17 4) 80 1 Q) (unitLeading (col T)) 125 := by
  have hz := (unit_order s.col_ne 0).trans s.col_zero
  obtain ⟨i,hi⟩ := CommonRow.index h (z := 0) (by rw [hz]; decide) (by rw [hz]; decide)
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  rw [unit_order g.col_ne] at ha hb
  have he := hi.crossing_covered g.toBranch s.first.bound s.second.bound hu hv hz
    (a := 1) rfl rfl (by decide) rfl rfl (by decide)
    ⟨0,by rw [show (col H).rootMultiplicity 0 = 1 by omega]; decide⟩ h.equation h.jn
  change i*16 = 2000 at he
  obtain rfl : i = 125 := by omega
  exact hi

end J2.Five400
