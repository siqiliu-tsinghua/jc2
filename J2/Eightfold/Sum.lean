module

public import J2.Eightfold.MotherAffine
public import J2.OneFifty.Endgame
public import J2.Poles.Face

/-! # Summing the third residues over all eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R T : Plane K} {f : Polynomial K} {J z a b v : K} {B : ℕ}
  (h : Face 2 3 3 2 B P Q f J)
include h

theorem silent (hz : f.rootMultiplicity z = 1) :
    Silent P Q 2 (f.rootMultiplicity z) 30 3 z := by
  rw [hz]
  rintro v ⟨U,V,hw,hu,he⟩
  by_contra hn
  have hh := hw.weight (by decide) hu (by decide) (he.trans_ne hn)
    (h.source.centered z) (by decide)
  norm_num at hh

theorem angle_law (hz : f.rootMultiplicity z = 8)
    (hv : Value (center z P) (center z Q) (2*8) 30 3 v) :
    Angle.Law (3*J) (amplitude f 8 z) v := by
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨A,B,T,form,hT,hT',hdiv⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 1) (b := 3) (d := 1)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hF hv
  rw [amplitude_factor hF]
  norm_num at form
  exact Angle.law form hn (mul_ne_zero (by norm_num) h.jn) hT hT' hdiv

variable (hw : Piece P Q T R (2*B) 30) (hborder : border T = border P)
include hw hborder

theorem sum_law {xs : List K} (hz : f.IsRoot 0) (hn : (0::xs).Nodup)
    (ht : ∀ z ∈ xs, f.rootMultiplicity z = 8)
    (hl : ∀ z : K, z ∉ xs → f.rootMultiplicity z ≤ 1) :
    ∃ w : K → K, (xs.map w).sum = entry R 3 (2*B-1) ∧
      ∀ z ∈ xs, Angle.Law (3*J) (amplitude f 8 z) (w z) := by
  obtain ⟨w,hw,hv⟩ := hw.gather (hborder.trans h.first) h.monic h.degree hz
    (by decide) (by decide : 3 < 30) hn (by intro z h; rw [ht z h]; decide)
    (by intro z ho he; exact silent h (by have := hl z he; omega))
  refine ⟨w,hw,?_⟩
  intro z he
  apply angle_law h (ht z he)
  simpa only [ht z he] using hv z he

theorem noncancel18 (hd : B = 18) (hz : f.rootMultiplicity 0 = 1)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ha : f.rootMultiplicity a = 8) : entry R 3 (2*B-1) ≠ 0 := by
  have ha' : a ≠ 0 := by rintro rfl; omega
  have hz' := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by omega)
  by_cases hs : ∀ z : K, z ≠ a → f.rootMultiplicity z ≤ 1
  · obtain ⟨w,hw,hv⟩ := sum_law h hw hborder (xs := [a]) hz' (by simp [Ne.symm ha'])
      (by simpa using ha) (by simpa using hs)
    simp at hw
    rw [← hw]
    exact (hv a (by simp)).nonzero (mul_ne_zero (by norm_num) h.jn)
  push Not at hs
  obtain ⟨b,hne,hb⟩ := hs
  have hb' : b ≠ 0 := by rintro rfl; omega
  have ht := (ho b).resolve_left (by omega)
  have hl : ∀ z : K, z ∉ [a,b] → f.rootMultiplicity z ≤ 1 := by
    intro z hm
    simp at hm
    have := three_orders h.monic.ne_zero hm.1 hm.2 hne.symm
    have := h.degree
    rcases ho z with ho|ho <;> omega
  obtain ⟨w,hw,hv⟩ := sum_law h hw hborder (xs := [a,b]) hz'
    (by simp [Ne.symm ha',Ne.symm hb',Ne.symm hne])
    (by simp [ha,ht]) hl
  intro he
  rw [he] at hw
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hw
  have hb'' := hv b (by simp)
  rw [show w b = -w a by linear_combination hw] at hb''
  obtain ⟨S,hs⟩ := h.clock
  exact Mother.no_pair hs h.monic (h.degree.trans hd) ho hne.symm ha ht
    ((hv a (by simp)).opposite (mul_ne_zero (by norm_num) h.jn) hb'')

end J2.Eightfold
