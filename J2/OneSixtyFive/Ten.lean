module

public import J2.Poles.Cancel
public import J2.Poles.Angle
public import J2.Poles.Gather
public import J2.Poles.Selection
public import J2.GD.Jet.Nodes

/-! # The two possible dominant multiplicities on the column of degree ten -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K]

namespace OneSixtyFive
open Poles GD

variable {P Q R : Plane K} {f g : Polynomial K} {J v z : K} {k i : ℕ}

abbrev Ten (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 2 3 5 4 10 6 P Q R f J

namespace Ten

variable [CharZero K] [IsAlgClosed K] (h : Ten P Q R f J)
include h

theorem nodes (h₀ : f.rootMultiplicity 0 = 1) : ∃ xs, Nodes 4 5 8 f xs := by
  obtain ⟨S,hs⟩ := h.clock
  have hh := hs.normalize
  rw [show unitLeading f = f by rw [unitLeading,h.monic.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hd : 0 < f.natDegree := by rw [h.degree]; decide
  have hz : 0 < f.rootMultiplicity 0 := by omega
  have h₁ : 1 < (unitLeading S).natDegree := by
    by_contra! hb
    obtain ⟨w,hw⟩ := hh.linear_root hd hb
    exact not_full_of_order h.monic.ne_zero hz (by rw [h.degree]; omega) w hw
  have ht : (unitLeading S).natDegree = 8 := by
    have := hh.degree hd h₁
    rw [h.degree] at this
    omega
  rw [← ht]
  exact hh.nodes h.monic (unit_monic hs.nonzero) hd
    (hh.at_root ((rootMultiplicity_pos h.monic.ne_zero).mp hz)).1

theorem order_le (h₀ : f.rootMultiplicity 0 = 1) (z : K) :
    f.rootMultiplicity z ≤ 3 := by
  by_contra! ht
  have hh : ∀ i ∈ [1], ∃ a, f.rootMultiplicity a = i := by
    intro i hi
    rw [List.mem_singleton] at hi
    exact ⟨0,h₀.trans hi.symm⟩
  have hd := order_le_degree f z
  rw [h.degree] at hd
  have he := h.tree (z := z) rfl (by omega) hh
  interval_cases f.rootMultiplicity z <;> revert he <;> decide +kernel

theorem single (z : K) (hi : i ≤ 7) :
    Silent P Q 2 1 40 i z := by
  rintro v ⟨B,T,hw,hb,hv⟩
  by_contra hn
  have he := hw.weight (by decide) hb (by omega : i+2*(2*5) < 40)
    (hv.trans_ne hn) (h.source.centered z) (by decide)
  omega

theorem early (hz : f.rootMultiplicity z = 2) :
    Silent P Q 2 2 40 6 z := by
  intro v hv
  obtain ⟨_,_,path,_,t⟩ := (h.chart hz (by decide)).forced (a := 7) (b := 3)
    (by decide +kernel) (by decide) rfl
  exact (hv.shifts (by decide) path).early (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide)

theorem cubic (hz : f.rootMultiplicity z = 2)
    (hv : Value (center z P) (center z Q) 4 40 7 v) :
    v^3 * amplitude f 2 z ^ 2 = -J/3 := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,T,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    (a := 7) (b := 3) (d := 1) h.first h.second (h.centered z)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hg hv
  have hh := he.double hn hd hr ht
  rw [amplitude_factor hg]
  norm_num at hh
  linear_combination (1/9)*hh

theorem seventh (hz : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z Q) 6 40 6 v) :
    v^7 * amplitude f 3 z ^ 3 = 3*J^2/49 := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,T,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    (a := 3) (b := 2) (d := 1) h.first h.second (h.centered z)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hg hv
  have hh := he.triple hn (by norm_num [h.jn]) hd hr ht
  rw [amplitude_factor hg]
  norm_num at hh
  linear_combination (1/196)*hh

end Ten
end OneSixtyFive
end J2
