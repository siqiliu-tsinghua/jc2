module

public import J2.PowerTrace.Site
public import J2.OneEighty.QuintTest
public import J2.GD.Triple25
public import J2.GD.Approximate
public import J2.Path.Covered
public import J2.ThreeTwentyThree.Table
public import J2.Path.Sieve
public import J2.Path.UniqueCenter

/-! # Weighted moments at a single quintuple point on each horizontal site -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles PairColumns MomentOrder

open scoped Classical

variable {K : Type*} [Field K] {P Q U V T H : Plane K} {A B R f : K[X]}
    {J z a u : K} {j i : ℕ}

namespace Quint

structure Site (P Q U V : Plane K) (z a : K) (f : K[X]) (J : K) : Prop
    extends Face 4 5 4 3 8 U V f J where
  root : f.rootMultiplicity a = 5
  light : ∀ t, t ≠ a → f.rootMultiplicity t ≤ 1
  series : Series (translateX z P) (translateX z Q) U V 32 4 1 8

variable [CharZero K]

theorem leading (h : EndForm 4 5 5 4 A B u J) (hj : J ≠ 0)
    (hd : R.degree < 20) (hr : R.coeff 19 = 0) (ht : A ∣ X^2*B-R) : False := by
  obtain ⟨f,g,t⟩ := h.compress hj (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨l,hl⟩ := GD.jet_exists 1 3 (by decide : 0 < 4) t.jet.base
  have hv := t.coefficient (j := 1) (p := 1) (w := 2) (d := 2) (v := 0)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr) (by simpa using ht) hl
  rw [zero_mul] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (pow_ne_zero _ t.unit))
  have h₁ := hl.first_coeff (by decide)
  have h₂ := hl.recurrence 2 (by decide)
  norm_num [Finset.sum_range_succ,hz,coeff_zero_eq_eval_zero,hl.value] at h₁ h₂
  apply OneEighty.Quint.root h t.unit hj
  have he₁ : A.coeff 16 = u^4*f.coeff 1 := t.small.read (by decide) (i := 1) (by decide)
  have he₂ : A.coeff 12 = u^4*f.coeff 2 := t.small.read (by decide) (i := 2) (by decide)
  rw [he₁,he₂]
  linear_combination -4*u^8*h₂ + 3*u^8*f.coeff 1*h₁

variable [IsAlgClosed K]

theorem Site.quiet (h : Site P Q U V z a f J)
    (hp : slice P 32 ≠ 0) (hb : Below P Q 32 j)
    (hj : j ≤ 3) (hi : i ≤ 6) (hw : 4*i+57 < 3*(j+25)) : Quiet U V 96 i := by
  apply isolate_one (m := 32) (z := a) (d := j) (by decide) (by omega)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  · intro t ht q v hh hv
    have ho : 0 < (border U).rootMultiplicity t :=
      (GD.root_mem (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero))).mp ht
    rw [h.first,order_pow h.monic.ne_zero] at ho hv
    by_cases he : t = a
    · subst t
      rw [h.root] at hv
      have hc := h.chart h.root (by decide)
      obtain ⟨_,_,path,_,w⟩ := hc.forced (a := 3) (b := 4) (by decide +kernel) (by decide) rfl
      obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
      apply delayed (p := 1) (q := 1) (N := 96) (i := i) (d := q) w (by decide) (hh rfl) hw (by omega)
      simpa only [pow_one] using hv
    exact MomentOrder.light (h.source.single.centered t) (by omega) (l := 4) (by decide)
      (by omega) ho (by have := h.light t he; omega) hv
  exact fun p hlt => PairColumns.read_at h.series (hb.monomial hlt) (by decide) hp (by omega)

theorem Site.exclude (h : Site P Q U V z a f J) (hp : slice P 32 ≠ 0)
    (hb : Below P Q 32 3) : False := by
  have ht := h.quiet hp hb (by decide) (i := 6) (by decide) (by decide)
  have hv := ht.at_order (by rw [h.first]; exact h.monic.pow _) (z := a) (k := 20)
    (by rw [h.first,order_pow h.monic.ne_zero,h.root]) (by decide) 2
  have hc := h.chart h.root (by decide)
  obtain ⟨_,_,path,_,w⟩ := hc.forced (a := 3) (b := 4) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  obtain ⟨L,hL,_⟩ := order_factor h.monic.ne_zero a
  rw [h.root] at hL
  have hf := w.endForm hc Shifts.refl h.first h.second (h.centered a) hL (d := 1) rfl
    (by decide) rfl
  rw [← pow_one (center a U)] at hv
  obtain ⟨R,hd,hr,hdiv⟩ := hv.weighted_power_leading (by decide) w.ap w.bp w.first
    w.second (y_lead K 3 4 2) rfl (by decide) hf.da
  exact leading hf (by norm_num [h.jn]) hd (by simpa using hr) (by simpa using hdiv)

open Sieve Opposite

theorem pair (h : Horizontal P Q T 4 5 56 8)
    (h₀ : 28 ∈ masses (row T)) (ht : 8 < (row T).rootMultiplicity z) :
    masses (row T) = [28,28] ∧ ∃ U V a f J, Site P Q U V z a f J := by
  obtain ⟨H,w,M,B,u,v,D,c,l,p,g,_,hm⟩ := h.routed ht (lo := 320) (hi := 323)
    (by decide) (by decide)
  have hs : (afterNine 320 323).filter (fun t => decide (t.candidate.g = 64 ∧
      t.candidate.shape.r = 4 ∧ t.candidate.shape.s = 5 ∧ t.height = 8)) =
      [track 4 5 56 8 28 8 4 1 4 3 5 ⟨28,4,[]⟩ [28,28],
       track 4 5 56 8 56 8 8 1 8 7 3 ⟨56,8,[]⟩ [56]] := by
    rw [to323]; decide +kernel
  have hl : track 4 5 56 8 M B u v D c l p (masses (row T)) ∈
      [track 4 5 56 8 28 8 4 1 4 3 5 ⟨28,4,[]⟩ [28,28],
       track 4 5 56 8 56 8 8 1 8 7 3 ⟨56,8,[]⟩ [56]] := by
    rw [← hs]
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩
    exact List.mem_filter.mpr ⟨g.remaining_mem hm,by simp [Track.nine,nineRow,track]⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,track,Track.mk.injEq,Candidate.mk.injEq,
    Case.mk.injEq,Sieve.Edge.mk.injEq,true_and] at hl
  rcases hl with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,_,hL⟩|⟨_,_,hL⟩
  · obtain ⟨a,_,ho,hh⟩ := g.toBranch.orbit_bound (l := 1) (by decide) (by decide +kernel)
    obtain ⟨U,V,J,hf,he⟩ := PairColumns.series g.toBranch (g.minimal.horizontal g.centered.left)
      (by decide) (e := 8) rfl
    exact ⟨hL,_,_,a,_,_,hf,ho a rfl,fun t ht => hh t (by simpa using ht),he⟩
  simp [hL] at h₀

theorem three (h : Horizontal P Q T 4 5 56 8)
    (h₀ : 28 ∈ masses (row T))
    (hm : masses (row T) = [28,28]) (hj : j ≤ 3) : Below P Q 32 j := by
  induction j with
  | zero => exact Below.start
  | succ j ih =>
    have hb : Below P Q 32 j := ih (by omega)
    apply Below.succ hb
    refine PairColumns.vanish h hb (k := 7) (by decide) (by decide)
      (n := 56) (p := 6+7*j) (by omega) ?_
    intro t ht A R hr hd hn
    have he : (row T).rootMultiplicity t ∈ masses (row T) :=
      (masses_mem _).mpr ⟨t,(GD.root_mem h.ne).mpr ht,rfl⟩
    simp [hm] at he
    obtain ⟨U,V,a,f,J,q⟩ := (pair h h₀ (z := t) (by omega)).2
    have hx := cost q.series hr (by decide) hd hn (i := if j = 0 then 5 else 6)
      (N := 96) (by split <;> decide) (by
        intro B W hw
        apply X_pow_dvd_iff.mpr
        intro i hi
        exact (q.quiet h.top_orders.1 hb (by omega) (by split at hi <;> omega : i ≤ 6)
          (by split at hi <;> omega)).entry (by decide) (by split at hi <;> omega)
          (by rw [q.first]; exact q.monic.pow _) (by rw [q.first,natDegree_pow,q.degree]) hw)
    rw [he,show 4*8 = 32 by decide]
    split at hx <;> omega

end Quint

theorem twoQuintics [CharZero K] [IsAlgClosed K] (g : Routed P Q H z 4 5 56 8 28 8 4 1 4 3 5 ⟨28,4,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have ho : (row T).rootMultiplicity 0 = 28 := h.order_zero g.centered
  have ht : 28 ∈ Opposite.masses (row T) :=
    (Opposite.masses_mem _).mpr ⟨0,(GD.root_mem h.ne).mpr (by omega),ho⟩
  obtain ⟨hm,U,V,a,f,J,q⟩ := Quint.pair h ht (z := 0) (by omega)
  exact q.exclude h.top_orders.1 (Quint.three h ht hm le_rfl)

end J2.ThreeTwentyThree
