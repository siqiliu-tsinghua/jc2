module

public import J2.ThreeEightyFour.TripleShade
import J2.Residue.RationalWeight
import J2.Residue.DoubleMoment
import J2.MomentOrder.Ceiling

/-! # Nine consecutive zero moments of the square quotient -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z v t : K} {f g : K[X]} {w a : K → K} {i : ℕ}

open TripleSixteen (SimpleOrTriple)
open scoped Classical

structure Sample (P Q : Plane K) (f : K[X]) (z J v t : K) : Prop where
  vn : v ≠ 0
  law : 3*t^2-6*t+1 = 0
  color : J = -10*t*(amplitude f 3 z)^2*v^5
  early : ∀ {g : K[X]} {i : ℕ} {d : K}, i < 10 →
    Value (center z (P^2)) (center z (vertical g*Q^2)) 18 100 i d → d = 0
  tenth : ∀ {g : K[X]} {d : K}, g.eval z = 0 →
    Value (center z (P^2)) (center z (vertical g*Q^2)) 18 100 10 d →
    d = (derivative g).eval z*(t*v^2)

theorem samples (h : Poles.Face 3 4 4 3 20 P Q f J) (hc : x K^5 ∣ Q^3-P^4)
    (hw : ∀ z ∈ group f 3, Value (center z P) (center z Q) 9 40 5 (w z)) :
    ∃ a : K → K, ∀ z ∈ group f 3, Sample P Q f z J (w z) (a z) := by
  have hh (z : K) : ∃ t, z ∈ group f 3 → Sample P Q f z J (w z) t := by
    by_cases hz : z ∈ group f 3
    · obtain ⟨U,V,b,r⟩ := terminal h hc ((mem_group (by decide)).mp hz) (hw z hz)
      have p := r.form.toCorner
      exact ⟨_,fun _ => ⟨p.ne.1,p.roots,p.invariant,fun hi hv => r.early hi hv,
        fun hg hv => r.tenth hv hg r.form.amplitude⟩⟩
    exact ⟨0,fun he => (hz he).elim⟩
  exact Classical.axiomOfChoice hh

theorem light (h : Poles.Face 3 4 4 3 20 P Q f J) (hi : i ≤ 10)
    (hv : Value (center z (P^2)) (center z (G*Q^2)) (6*1) 100 i v) : v = 0 := by
  have hp : PowerSource P (G*Q^2) 12 32 3 :=
    ⟨Q,16,2,dvd_mul_left _ _,rfl,h.source⟩
  obtain ⟨_,_,hh,hq,hr⟩ := hv
  by_contra hn
  have := hh.rational_weight (by decide) hq (by omega : i+2*24 < 100)
    (hr.trans_ne hn) ((hp.denominator (by decide : 0 < 2)).centered z) (by decide)
  omega

theorem group_sum (h : Poles.Face 3 4 4 3 20 P Q f J) (hs : SimpleOrTriple f)
    (hi : i ≤ 10) (hw : AtIndex (P^2) (vertical g*Q^2) (6*20) 100 i v) :
    ∃ d : K → K, (∑ z ∈ group f 3, d z) = v ∧ ∀ z ∈ group f 3,
      Value (center z (P^2)) (center z (vertical g*Q^2)) 18 100 i (d z) := by
  obtain ⟨d,he,hr⟩ := hw.root_sum (c := 1)
    (by rw [map_one,one_mul,map_pow,h.first,← pow_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  refine ⟨d,?_,?_⟩
  · rw [← he]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have ht := (GD.root_mem h.monic.ne_zero).mp hz
    have hv := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp ht)
    have hl := hs z (mt (mem_group (by decide)).mpr hn)
    rw [show f.rootMultiplicity z = 1 by omega] at hv
    exact light h hi hv
  intro z hz
  have hl := (mem_group (by decide)).mp hz
  have hv := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rw [hl] at hv
  exact hv

omit [CharZero K] [IsAlgClosed K] in
theorem reversed (h : Data 3 4 4 3 20 5 P Q R f J) :
    Moment.Ratio (invert 5 120 (P^2)) (invert 5 160 (Q^2)) 576 768 2 := by
  have ht := h.table.source h.toFace.source (by decide) (E' := 288) rfl (F' := 384) rfl
  have hp : invert 5 120 (P^2) = (invert 5 60 P)^2 := h.table.first.reindex_pow 1 2
  have hq : invert 5 160 (Q^2) = (invert 5 80 Q)^2 := h.table.invert_power 2
  have ho : Moment.Order (invert 5 60 P) (invert 5 80 Q) 288 384 2 := by
    obtain ⟨u,hu⟩ := ht
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  rw [hp,hq]
  exact (ho.power 2).denominator (by decide : 0 < 2)

theorem tenth_zero (h : Data 3 4 4 3 20 5 P Q R f J) (hs : SimpleOrTriple f)
    (ht : ∀ z ∈ group f 3, Sample P Q f z J (w z) (a z))
    (hg : g.Monic) (hd : g.natDegree ≤ 8) :
    AtIndex (P^2) (vertical g*Q^2) (6*20) 100 10 0 := by
  obtain ⟨S,hS⟩ := table (h.table.monic.pow 2) (by decide) (by decide)
    (level_pow h.table.first 2) (level_pow h.table.second 2)
  refine MomentOrder.reverse_test hS (by decide) (by decide) (reversed h)
    (E := 24) (F := 32) rfl rfl (by decide) rfl hg (by omega) ?_
  intro p hp j hj
  refine ⟨X^p,monic_X_pow p,natDegree_X_pow p,?_⟩
  intro d hv
  have hi : j < 10 := by omega
  obtain ⟨b,hb,hl⟩ := group_sum h.toFace hs hi.le hv
  rw [← hb]
  exact Finset.sum_eq_zero fun z hz => (ht z hz).early hi (hl z hz)

theorem derivative_moments (h : Data 3 4 4 3 20 5 P Q R f J) (hs : SimpleOrTriple f)
    (ht : ∀ z ∈ group f 3, Sample P Q f z J (w z) (a z))
    (hg : g.Monic) (hd : g.natDegree ≤ 8) (hn : ∀ z ∈ group f 3, g.eval z = 0) :
    ∑ z ∈ group f 3, (derivative g).eval z*(a z*w z^2) = 0 := by
  obtain ⟨b,hb,hl⟩ := group_sum h.toFace hs le_rfl (tenth_zero h hs ht hg hd)
  rw [← hb]
  exact Finset.sum_congr rfl fun z hz => ((ht z hz).tenth (hn z hz) (hl z hz)).symm

end J2.ThreeEightyFour.TripleColumn
