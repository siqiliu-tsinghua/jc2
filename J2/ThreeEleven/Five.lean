module

public import J2.TwoNinetyFour.Fifth
public import J2.MomentOrder.Ceiling
public import J2.Poles.GroupMoments
public import J2.Poles.Angle
public import J2.Cover.Masses
public import J2.Cover.Full

/-! # Two zero moments for at most two quintuple roots in the degree seventeen column -/

@[expose] public section
noncomputable section
namespace J2.ThreeEleven.Five
open Polynomial Residue Poles

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R G : Plane K} {f : K[X]} {z J v : K} {i j : ℕ}

def Few (f : K[X]) : Prop :=
  (group f 5).card ≤ 2 ∧ ∀ z : K, f.rootMultiplicity z ≠ 5 → f.rootMultiplicity z ≤ 3

theorem few (h : Branch P Q H z 102 2 3 85 17 6 1 17 5 5) :
    Few (GD.unitLeading (col H)) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 85 17 6 1 17 5 5).corners 2 3 =
    [(1,[5,3,3,3]),(1,[5,5,2,2]),(1,[5,5,3,1])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  obtain ⟨xs,_,he,hh,hl⟩ := Cover.large (h.column_positions ho) 3
  have ha := (Cover.positive_zero h).2
  constructor
  · have hb : xs.length ≤ 2 := by
      rcases hc with ⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩ <;> rw [hc] at he <;> rw [he] <;> decide
    apply le_trans _ (xs.toFinset_card_le.trans hb)
    apply Finset.card_le_card
    intro t ht
    have hw := (mem_group (by decide : 0 < 5)).mp ht
    apply List.mem_toFinset.mpr
    by_contra hn
    have := hl t (by rintro rfl; omega) hn
    omega
  intro t ht
  by_cases hn : t = 0
  · subst t; omega
  apply hl t hn
  intro hx
  obtain ⟨hu,hv⟩ := hh t hx
  rcases hc with ⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩ <;> rw [hc] at hu <;> simp at hu <;> omega

theorem light (h : Face 2 3 17 5 17 P Q f J) (hi : i ≤ 20)
    (hp : 0 < f.rootMultiplicity z) (hz : f.rootMultiplicity z ≤ 3)
    (hv : Value (center z P) (center z (G*Q)) (2*f.rootMultiplicity z) 96 i v) : v = 0 := by
  obtain ⟨_,_,ht,hq,hr⟩ := hv
  by_contra hn
  have hw := ht.power_weight (by omega) hq (by omega : i+2*(2*17) < 96)
    (hr.trans_ne hn) ((h.source.multiple G).centered z) (by omega)
  have := hw.trans (mul_le_mul_of_nonneg_right
    (by omega : (↑(2*17:ℕ):ℤ)+i-↑(3*17:ℕ) ≤ 3) (Int.natCast_nonneg _))
  omega

theorem early (h : Face 2 3 17 5 17 P Q f J) (hs : Few f) (hi : i < 20)
    (hw : AtIndex P (G*Q) (2*17) 96 i v) : v = 0 := by
  obtain ⟨w,he,hr⟩ := hw.root_sum (c := 1) (by rw [map_one,one_mul,h.first])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t hm => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp hm
  have ht := hr t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  by_cases hn : f.rootMultiplicity t = 5
  · rw [hn] at ht
    exact weight_early (h.chart hn (by decide)) (a := 10) (b := 3)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) ht
  exact light h hi.le hp (hs.2 _ hn) ht

theorem tests (h : Data 2 3 17 5 17 7 P Q R f J) (hs : Few f)
    (hj : j < 2) : Test P Q (2*17) 96 20 j := by
  refine ⟨vertical (X^j),0,by simp,fun _ => rfl,?_⟩
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 204) rfl (F' := 306) rfl (by decide) (natDegree_X_pow _) (monic_X.pow _)
    (by omega) ?_
  intro p hp i hi
  exact ⟨X^p,monic_X.pow _,natDegree_X_pow _,fun _ => early h.toFace hs (by omega)⟩

theorem quintuple (h : Face 2 3 17 5 17 P Q f J) (hz : f.rootMultiplicity z = 5)
    (hv : Value (center z P) (center z Q) 10 96 20 v) : v ≠ 0 := by
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,D,t,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 10) (b := 3) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hg hv
  have hn : 2*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  have hh := TwoNinetyFour.amplitude (J := 2*J) (by convert t using 1; push_cast; ring)
    hn hd hr ht
  intro he
  rw [he] at hh
  simp [h.jn] at hh

theorem exclude (h : Branch P Q H z 102 2 3 85 17 6 1 17 5 5) : False := by
  obtain ⟨_,_,_,_,d,_,_⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  have hs := few h
  obtain ⟨w,hm,hv⟩ := d.toFace.group_moments (a := 10) (b := 3) (k := 5) (i := 20) (N := 96)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) rfl rfl (by decide) (fun _ => tests d hs)
    (fun z hz hn _ _ ht => light d.toFace le_rfl hz (hs.2 _ hn) ht)
  obtain ⟨T,ht,_⟩ := hm.interpolate ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩
    (fun z hz => quintuple d.toFace ((mem_group (by decide)).mp hz) (hv z hz))
  have := hs.1
  omega

end J2.ThreeEleven.Five
