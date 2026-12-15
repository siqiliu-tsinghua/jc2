module

public import J2.MomentOrder.Group
public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Path.Crossing
public import J2.Cluster.Unique

/-! # Full crossing tables with one heavy multiplicity class -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

open Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q R H : Plane K} {f : K[X]} {z J : K}
    {r s g M B u v D c k γ l m N i : ℕ}

/-- A marked heavy root moved to zero. There may be other roots of the
same multiplicity. At least one root is strictly lighter. -/
structure FullClass (r s D c B γ k l : ℕ) (P Q R : Plane K) (f : K[X]) (J : K) : Prop
    extends Data r s D c B γ P Q R f J where
  root : f.rootMultiplicity 0 = k
  masses : ∀ t, f.rootMultiplicity t ≤ l ∨ f.rootMultiplicity t = k
  count : (group f k).card*k < B

theorem full_class_at [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v D c k)
    (hγ : γ = u+v) (he : D+v*g = B*γ) (h₀ : D ≤ c*(l+1)) (hk : l < k)
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      t.2.all fun j => decide (j ≤ l ∨ j = k)) = true) :
    ∃ U V W : Plane K, ∃ x J, FullClass r s D c B γ k l U V W
      ((GD.unitLeading (col H)).comp (X+C x)) J := by
  obtain ⟨U,V,W,J,t,_,_⟩ := Cover.full h hγ he
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hm := List.all_eq_true.mp hc _ (h.corners ho hz)
  let f := GD.unitLeading (col H)
  have ha (a : K) : (f.comp (X+C x)).rootMultiplicity a = f.rootMultiplicity (a+x) := by
    rw [order_comp t.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hn := Cover.positive_zero h
  obtain ⟨_,hclock⟩ := t.clock
  have h₁ : f.rootMultiplicity 0 ≤ l := Nat.le_of_lt_succ
    (Nat.lt_of_mul_lt_mul_left ((lt_of_le_of_ne hn.2 (hclock.no_resonance 0)).trans_le h₀))
  have t' := t.translate x
  refine ⟨_,_,_,x,_,t',by rw [ha,zero_add]; exact hx x rfl,?_,?_⟩
  · intro a
    rw [ha]
    by_cases hu : a+x = 0
    · rw [hu]; exact Or.inl h₁
    rw [hh.order hu]
    by_cases h' : L.rootMultiplicity ((a+x)^v) ≤ l
    · exact Or.inl h'
    have hmem := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr
      (by omega : 0 < L.rootMultiplicity ((a+x)^v)),rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hm _ hmem)
  rw [← t'.degree]
  apply group_lt t'.monic.ne_zero (z := -x)
  · rw [ha,neg_add_cancel]; exact hn.1
  · rw [ha,neg_add_cancel]; exact (h₁.trans_lt hk).ne

theorem full_class [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v D c k)
    (hγ : γ = u+v) (he : D+v*g = B*γ) (h₀ : D ≤ c*(l+1)) (hk : l < k)
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      t.2.all fun j => decide (j ≤ l ∨ j = k)) = true) :
    ∃ U V W : Plane K, ∃ f J, FullClass r s D c B γ k l U V W f J := by
  obtain ⟨_,_,_,_,_,hh⟩ := full_class_at h hγ he h₀ hk hc
  exact ⟨_,_,_,_,_,hh⟩

theorem full_index [CharZero K] [IsAlgClosed K] (h : Branch P Q H z g r s M B u v D c k)
    (hγ : γ = u+v) (he : D+v*g = B*γ) (h₀ : D ≤ c*(l+1)) (hk : l < k)
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      t.2.all fun j => decide (j ≤ l ∨ j = k)) = true)
    (hi : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      decide (i ∈ t.2)) = true) :
    ∃ U V W : Plane K, ∃ f J, FullClass r s D c B γ k l U V W f J ∧ Cluster.Parent U r D i := by
  obtain ⟨U,V,W,x,J,t⟩ := full_class_at h hγ he h₀ hk hc
  obtain ⟨L,_,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hm := of_decide_eq_true (List.all_eq_true.mp hi _ (h.corners ho hz))
  obtain ⟨y,_,hy⟩ := Cluster.realize h.col_ne hh hm
  refine ⟨U,V,W,_,J,t,?_⟩
  intro d e _ hd
  have hw := hd (y-x)
  rw [t.first,order_pow t.monic.ne_zero,order_comp (GD.unit_monic h.col_ne).ne_zero (by simp),
    eval_add,eval_X,eval_C,sub_add_cancel,GD.unit_order h.col_ne,hy] at hw
  exact cancel_step (Nat.zero_lt_of_lt t.left) hw

namespace FullClass

theorem shear (t : FullClass r s D c B γ k l P Q R f J) (hi : 0 < i) (ht : i ≤ γ) (z : K) :
    FullClass r s D c B γ k l (subst (x K) (shiftY i z) P)
      (subst (x K) (shiftY i z) Q) (subst (x K) (shiftY i z) R) f J :=
  ⟨t.toData.shear hi ht z,t.root,t.masses,t.count⟩

theorem value (t : FullClass r s D c B γ k l P Q R f J)
    (h : Quiet P Q N i) (hk : 0 < k) (m : ℕ) :
    Value P (y K^m*Q) (r*k) N i 0 := by
  have hr := Nat.zero_lt_of_lt t.left
  have ho : (border P).rootMultiplicity 0 = r*k := by
    rw [t.first,order_pow t.monic.ne_zero,t.root]
  simpa [center] using h.at_order t.table.monic.border_monic ho (Nat.mul_pos hr hk) m

end FullClass

end J2.MomentOrder
