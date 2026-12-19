module

public import J2.ThreeEightyFour.Octave
public import J2.ThreeEightyFour.Quartet
import J2.Poles.NestedSplit
import J2.Residue.ScaleZero

/-! # The root of order four enforces an integral split at the root of order eight -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Residue Poles Cluster CommonRow Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V W T R : Plane K} {f g L A B S : K[X]} {u v w t J z a b c d p q : K}

theorem eight_choices : ((live 3 4 24 8 4 0 1 8).filter (compatible 3 4 24 150)).all
    (fun p => decide (p.a = 2 ∧ p.b = 1 ∧ p.d = 8 ∧ p.e = 6 ∧
      3 ∈ p.zero::p.orders ∧ 1 ∈ p.zero::p.orders) &&
      (p.zero::p.orders).all fun m => decide (m ≤ 1 ∨ m = 3)) = true := by
  decide +kernel

theorem eighth (h : Exterior 3 4 24 8 12 150 2 P Q f J) (h₀ : f.rootMultiplicity 0 = 4)
    (hz : f.rootMultiplicity z = 8) (hv : Value (center z P) (center z Q) 24 400 28 0) :
    False := by
  have hh := h.toFace.chart hz (by decide)
  have hp : Parent (center z P) 3 24 4 :=
    parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq h₀) z
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,c,s,ho,hl⟩ := h.index.choices hz hh hp
    (by decide +kernel)
  have hc := List.all_eq_true.mp eight_choices _ hl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨rfl,rfl,rfl,rfl,h₃,h₁⟩,hrest⟩ := hc
  obtain ⟨α,β,J',hα,_,h'⟩ := normalized_child g t c s
  have hx := (hv.shifts (by decide) path).next (by decide) t.ap t.bp t.first t.second
    (j := 10) (M := 128) rfl (by decide)
  have exists_order (m : ℕ) (hm : m ∈ (col H).rootMultiplicity 0::masses L) :
      ∃ a : K, (GD.unitLeading (col H)).rootMultiplicity a = m := by
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨0,ho.order_zero⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize (s.col_ne t.bp) ho hm
    exact ⟨x,(GD.unit_order (s.col_ne t.bp) x).trans hx⟩
  refine impossible h' (hx.scale_zero hα β) ?_ (exists_order 3 h₃) (exists_order 1 h₁)
  intro w
  by_cases hw : w = 0
  · rw [hw,ho.order_zero]
    exact of_decide_eq_true (List.all_eq_true.mp hrest _ List.mem_cons_self)
  rw [ho.order hw,pow_one]
  by_cases hn : L.rootMultiplicity w = 0
  · left; omega
  exact of_decide_eq_true (List.all_eq_true.mp hrest _ (List.mem_cons_of_mem _
    ((masses_mem L).mpr ⟨w,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)))

theorem fourth (h : Exterior 3 4 24 8 12 150 2 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hv : Value (center z P) (center z Q) 12 400 28 v) : v = 0 := by
  by_contra hn
  have hh := h.toFace.chart hz (by decide)
  obtain ⟨U,V,H,i,j,d,e,L,path,g,t,c,s,ho,hl⟩ := h.index.choices hz hh hh.parent_index
    (by decide +kernel)
  have hs : i = 5 ∧ j = 1 ∧ d = 4 ∧ e = 3 ∧
      3 ∈ (col H).rootMultiplicity 0::masses L := by
    rw [Quartets.choices] at hl
    simp only [List.mem_cons,Choice.mk.injEq,List.not_mem_nil,or_false] at hl
    rcases hl with ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ | ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ |
      ⟨rfl,rfl,rfl,rfl,h₀,hL⟩ <;> simp [h₀,hL]
  obtain ⟨rfl,rfl,rfl,rfl,h₃⟩ := hs
  have ht : ∃ a : K, (col H).rootMultiplicity a = 3 := by
    rcases List.mem_cons.mp h₃ with h₃|h₃
    · exact ⟨0,h₃.symm⟩
    obtain ⟨a,_,ha⟩ := Cluster.realize (s.col_ne t.bp) ho h₃
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := ht
  obtain ⟨x,q,m,hq,hp,hx,hu⟩ := (hv.shifts (by decide) path).descend hn g.rp g.kp t s
    (j := 3) (M := 100) rfl (by decide) (by decide)
  by_cases he : x = a
  · subst x
    rw [ha] at hx
    subst m
    obtain ⟨_,_,path',_,t'⟩ := (g.child t c s a ha (by decide)).forced (a := 5) (b := 4)
      (by decide +kernel) (by decide) (by decide)
    exact hq ((hu.shifts (by decide) path').early (by decide) t'.ap t'.bp t'.first t'.second
      (by decide) (by decide))
  have ht := Cover.two_orders (s.col_ne t.bp) he
  rw [ha,hx,s.degree t.bp] at ht
  obtain rfl : m = 1 := by omega
  obtain ⟨B,R,hr,hb,hr'⟩ := hu
  have hw := hr.weight (by decide) hb (by decide) (hr'.trans_ne hq)
    ((g.focus_source t c).centered x) (by decide)
  norm_num at hw

end J2.ThreeEightyFour.Half
