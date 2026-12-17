module

public import J2.MomentOrder.Ceiling
public import J2.Poles.GroupMoments
public import J2.GD.Triples.Law
public import J2.Cover.Full

/-! # Three vanishing moments at the triple roots of a degree sixteen face -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Residue Poles GD.Triples

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R G : Plane K} {f : K[X]} {z J v : K} {j i : ℕ}

def SimpleOrTriple (f : K[X]) : Prop := ∀ z : K, f.rootMultiplicity z ≠ 3 → f.rootMultiplicity z ≤ 1

theorem simple {B : ℕ} (h : Face 3 4 4 3 B P Q f J) (hi : i ≤ 5)
    (hv : Value (center z P) (center z (G*Q)) (3*1) 40 i v) : v = 0 := by
  obtain ⟨_,_,hp,hq,hr⟩ := hv
  by_contra hn
  have := hp.power_weight (by decide) hq (by omega : i+2*(3*4) < 40)
    (hr.trans_ne hn) ((h.source.multiple G).centered z) (by decide)
  omega

theorem early {B : ℕ} (h : Face 3 4 4 3 B P Q f J) (hs : SimpleOrTriple f) (hB : 0 < B)
    (hi : i < 5) (hw : AtIndex P (G*Q) (3*B) 40 i v) : v = 0 := by
  obtain ⟨w,he,hr⟩ := hw.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) hB (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have ht := hr t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases hn : f.rootMultiplicity t = 3
  · rw [hn] at ht
    exact weight_early (h.chart hn (by decide)) (a := 5) (b := 4)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) ht
  rw [show f.rootMultiplicity t = 1 by have := hs t hn; omega] at ht
  exact simple h hi.le ht

/-- In the reversed chart the ceiling for the first nonzero moment is
4 + (j+1)/4. At j = 0, 1, 2 this lies strictly below the fifth row. -/
theorem tests (h : Data 3 4 4 3 16 5 P Q R f J) (hs : SimpleOrTriple f)
    (hj : j < 3) : Test P Q (3*16) 40 5 j := by
  refine ⟨vertical (X^j),0,by simp,fun _ => rfl,?_⟩
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 228) rfl (F' := 304) rfl (by decide) (natDegree_X_pow _) (monic_X.pow _)
    (by omega) ?_
  intro p hp i hi
  exact ⟨X^p,monic_X.pow _,natDegree_X_pow _,fun _ => early h.toFace hs (by decide) (by omega)⟩

theorem zero_moments (h : Face 3 4 4 3 16 P Q f J) (hs : SimpleOrTriple f)
    (ht : ∀ j < 3, Test P Q (3*16) 40 5 j) :
    ∃ w : K → K, InitialMoments (group f 3) w 3 ∧
      ∀ z ∈ group f 3, Value (center z P) (center z Q) 9 40 5 (w z) := by
  refine h.group_moments (a := 5) (b := 4) (k := 3) (i := 5) (N := 40)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) rfl rfl (by decide) ht ?_
  intro z hz hn G v hv
  rw [show f.rootMultiplicity z = 1 by have := hs z hn; omega] at hv
  exact simple h le_rfl hv

end J2.TripleSixteen
