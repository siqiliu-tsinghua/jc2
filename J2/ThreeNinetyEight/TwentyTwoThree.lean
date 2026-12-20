module

public import J2.ThreeNinetyEight.TwentyTwoQuiet
public import J2.Poles.GroupMoments
import J2.Poles.JetGap
import J2.Small360.Shift

/-! # A linear moment separates the two possible triple children at index seventy-seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.TwentyTwo
open Polynomial Residue Poles MomentOrder CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l p q d e r : ℕ}

open Opposite
open scoped Classical

structure Thirds (P Q : Plane K) (z : K) (U V H : Plane K) : Prop extends
    Fork P Q z 6 3 1 4 6 U V H where
  triple : ∃ t, (GD.unitLeading (col H)).rootMultiplicity t = 3
  roots : ∀ t, 0 < (GD.unitLeading (col H)).rootMultiplicity t →
    (GD.unitLeading (col H)).rootMultiplicity t = 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 3

set_option maxHeartbeats 800000 in
theorem thirds (h : Scene P Q f J 77) (hz : f.rootMultiplicity z = 6) :
    ∃ U V H, Thirds P Q z U V H := by
  obtain ⟨U,V,H,p,q,d,e,L,path,c,t,u,sp,ho,hl⟩ := choices h.toExterior h.sizes hz (.inr rfl)
  rw [show (live 2 3 22 9 2 0 1 6).filter (compatible 2 3 22 77) =
    [⟨3,1,4,6,3,[1,1,1]⟩,⟨3,1,4,6,3,[3]⟩,⟨3,1,4,6,1,[3,1,1]⟩,⟨3,1,4,6,0,[3,1,1,1]⟩,
     ⟨3,1,4,6,0,[3,3]⟩] by decide +kernel] at hl
  have ht : p = 3 ∧ q = 1 ∧ d = 4 ∧ e = 6 ∧
      (3 = (col H).rootMultiplicity 0 ∨ 3 ∈ masses L) ∧
      (∀ i, 0 < i → (i = (col H).rootMultiplicity 0 ∨ i ∈ masses L) → i = 1 ∨ i = 3) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Choice.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩|
      ⟨rfl,rfl,rfl,rfl,h₀,hs⟩|⟨rfl,rfl,rfl,rfl,h₀,hs⟩ <;> simp [hs,h₀] <;> grind
  obtain ⟨rfl,rfl,rfl,rfl,hm,hr⟩ := ht
  refine ⟨U,V,H,⟨path,c,t,u,sp⟩,position ho hm,fun w hw => hr _ hw ?_⟩
  by_cases hn : w = 0
  · exact .inl (hn ▸ ho.order_zero)
  rw [ho.order hn,pow_one] at hw ⊢
  exact .inr ((masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hw,rfl⟩)

theorem triple_value (h : Chart P Q 2 3 4 6 3) (hv : Value P Q 6 256 4 v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 1 1) rfl
  obtain ⟨L,hL,he⟩ := h'.monic_end t (δ := 1) rfl (by decide) rfl (by decide) (by decide) (by decide)
  have ha : (initialCol U 1 1 6).natDegree = 6 := h'.first.column_degree t.ap t.bp t.first
  have hb : (initialCol V 1 1 9).natDegree = 9 := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hR,hc,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) ha
  rw [zero_mul] at hc
  obtain ⟨T,hT,ht,hU⟩ := GD.unit_remainder
    (by intro hz; rw [hz,natDegree_zero] at ha; contradiction)
    (by intro hz; rw [hz,natDegree_zero] at hb; contradiction) hR hc hdiv
  have hx := Small360.triple_law he one_ne_zero hL (.inl rfl) (w := 0)
    (Amplitude.of_lead he.da (by decide) hT (by rw [zero_mul]; exact ht) hU)
  norm_num [hL] at hx

namespace Thirds
variable (g : Thirds P Q z U V H)
include g

theorem simple (hw : (GD.unitLeading (col H)).rootMultiplicity w = 1)
    (hi : i ≤ 4) (hv : Value (center w (focus 3 1 12 U)) (center w (W*focus 3 1 18 V))
       2 256 i v) : v = 0 :=
  weight_early (g.child hw (by decide)) (by decide +kernel) (by decide : Nat.Coprime 7 2)
    rfl (by omega) (by decide) hv

theorem early (hi : i < 25+3*j) (hi' : i ≤ 28)
    (hv : Value U (y K^j*V) 12 512 i v) : v = 0 := by
  by_contra hn
  have hl := width g.tie hv (by decide) hn (l := min j 30) (by omega) (by omega)
  have hh := descend g.tie hv (by decide) (by omega) (n := i-21-3*j) (by omega)
  obtain ⟨B,R,hr,he,ho⟩ := g.order hh
  obtain ⟨w,l,T,S,hl,_,ha,_,hT,hS,h₀⟩ :=
    hr.local_pole (by decide) (by omega : i-21-3*j < 256) (he.trans_ne hn)
  rw [ho] at ha
  rcases g.roots w (by omega) with hm|hm
  · have hl' : l = 2 := by omega
    rw [hl'] at hT hS h₀
    exact h₀ (g.simple (i := i-21-3*j) (W := y K^j) hm (by omega) ⟨T,S,hT,hS,rfl⟩)
  have hl' : l = 6 := by omega
  rw [hl'] at hT hS h₀
  exact h₀ (weight_early (i := i-21-3*j) (G := y K^j) (N := 256) (g.child hm (by decide)) (by decide +kernel)
    (by decide : Nat.Coprime 1 1) rfl (by omega) (by decide) ⟨T,S,hT,hS,rfl⟩)

end Thirds

theorem Thirds.conflict (g : Thirds P Q z U V H)
    (hv : ∀ j < 2, Value U (y K^j*V) 12 512 (25+3*j) 0) : False := by
  let F := GD.unitLeading (col H)
  obtain ⟨hm,hd,⟨a,ha,hp⟩,_⟩ := g.split.normalized g.tie
  have read (j : ℕ) (hj : j < 2) : ∃ u : K → K, (∑ w ∈ group F 3, u w) = 0 ∧
      ∀ w ∈ group F 3, Value (center w (focus 3 1 12 U)) (center w (y K^j*focus 3 1 18 V))
        6 256 4 (u w) := by
    obtain ⟨u,hu,hw⟩ := (descend g.tie (hv j hj) (by decide) (by omega)
      (n := 4) (by omega)).root_sum hp ha hm hd (by decide) (by decide) (by decide)
    refine ⟨u,?_,?_⟩
    · rw [← hu]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro t ht hn
      have hl := (GD.root_mem hm.ne_zero).mp ht
      have ht' := hw t ((rootMultiplicity_pos hm.ne_zero).mp hl)
      rcases g.roots t hl with hr|hr
      · rw [hr] at ht'
        exact g.simple hr (by decide) ht'
      exact (hn (Finset.mem_filter.mpr ⟨ht,hr⟩)).elim
    intro w hw'
    have hl := (mem_group (by decide : 0 < 3)).mp hw'
    change (GD.unitLeading (col H)).rootMultiplicity w = 3 at hl
    have ht := hw w ((rootMultiplicity_pos hm.ne_zero).mp (by omega))
    rwa [hl] at ht
  obtain ⟨u,_,hu⟩ := read 0 (by decide)
  simp only [pow_zero,one_mul] at hu
  have hx : InitialMoments (group F 3) u 2 := by
    intro j hj
    obtain ⟨v,hv',hw⟩ := read j hj
    rw [← hv']
    refine Finset.sum_congr rfl fun t ht => ?_
    have hl := (mem_group (by decide : 0 < 3)).mp ht
    have he := (g.child hl (by decide)).weight_value (by decide +kernel)
      (by decide : Nat.Coprime 1 1) rfl rfl (by decide) (hu t ht) (hw t ht)
    simpa only [map_pow,border_y,eval_pow,eval_X] using he.symm
  obtain ⟨t,ht⟩ := g.triple
  obtain ⟨A,hA,_⟩ := hx.interpolate ⟨t,(mem_group (by decide : 0 < 3)).mpr ht⟩
    (fun t ht => triple_value (g.child ((mem_group (by decide : 0 < 3)).mp ht)
      (by decide)) (hu t ht))
  have hh := group_bound F 3
  change F.natDegree = 6 at hd
  omega

theorem quiet77 (h : Scene P Q f J 77) (hi : i ≤ 28) : Quiet P Q 512 i := by
  apply h.quiet (by omega)
  intro l hl past
  apply h.sparse_six (by omega) (width := (l-22)/3) (by omega)
  · intro _ _ h₇
    contradiction
  intro z hz j v hj hv
  obtain ⟨U,V,H,g⟩ := thirds h hz
  exact g.early (by omega) (by omega) (h.move hz (by decide) past g.path hv)

theorem no77 (h : Scene P Q f J 77) (hz : f.rootMultiplicity z = 6) : False := by
  obtain ⟨U,V,H,g⟩ := thirds h hz
  apply g.conflict
  intro j hj
  exact h.read hz (by decide) g.path (fun _ hi => quiet77 h (by omega)) j

end J2.ThreeNinetyEight.TwentyTwo
