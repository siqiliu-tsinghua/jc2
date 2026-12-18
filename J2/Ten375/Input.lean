module

public import J2.Ten375.Double
public import J2.Ten375.Triple
public import J2.RatioMoment.Table
public import J2.Cover.Full
public import J2.Cover.Representatives
public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # The possible lists of positive multiplicities on the line of degree 25 -/

@[expose] public section
noncomputable section
namespace J2.Ten375
open Polynomial Residue Poles
open scoped Classical

open Cluster MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}
open RatioMoment

structure Setup (P Q : Plane K) (f L : K[X]) (J : K) : Prop
    extends Face 2 3 25 4 25 P Q f J where
  orbit : Orbits f L 1 5
  orders : Opposite.masses L = [10,5,5] ∨ Opposite.masses L = [10,10] ∨
    Opposite.masses L = [15,5]
  tests : Control P Q 50 50 75

theorem input {k : ℕ} (g : Branch P Q H z 125 2 3 100 25 5 1 25 4 k) (hk : k = 10 ∨ k = 15) :
    ∃ P Q : Plane K, ∃ f L J z, Setup P Q f L J ∧ f.rootMultiplicity z = k := by
  obtain ⟨P,Q,R,J,h,_,_⟩ := Cover.full g (γ := 6) rfl rfl
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have hL : Opposite.masses L = [10,5,5] ∨ Opposite.masses L = [10,10] ∨
      Opposite.masses L = [15,5] := by
    have hw : ((Sieve.Edge.mk 100 25 5 1 25 4 k).corners 2 3).all (fun t =>
        decide (t.2 = [10,5,5] ∨ t.2 = [10,10] ∨ t.2 = [15,5])) = true := by
      rcases hk with rfl|rfl <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hw _ (g.corners ho hz))
  have hd : L.natDegree = 20 := by
    rw [← Opposite.masses_total]
    rcases hL with ht|ht|ht <;> rw [ht] <;> rfl
  have ht := g.column_positions ho
  rw [hd] at ht
  have hw := of_table h.table (by decide) (by decide) h.toFace.source (by decide)
    (E' := 250) (F' := 375) rfl rfl (by decide) (by decide : 0 < 1) 1
  obtain ⟨a,_,ha,_⟩ := Cover.orbit g
  exact ⟨P,Q,_,L,J,a,⟨h.toFace,ht,hL,by simpa only [pow_one] using hw⟩,ha a rfl⟩

namespace Setup

variable (h : Setup P Q f L J)
include h

omit [IsAlgClosed K] in
theorem mass (hz : 0 < f.rootMultiplicity z) :
    f.rootMultiplicity z = 5 ∨ f.rootMultiplicity z = 10 ∨ f.rootMultiplicity z = 15 := by
  by_cases he : z = 0
  · rw [he,h.orbit.order_zero]; exact Or.inl rfl
  rw [h.orbit.order he] at hz ⊢
  have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.orbit.ne).mpr hz,rfl⟩
  rcases h.orders with hr|hr|hr <;> simp [hr] at hh ⊢ <;> omega

omit [CharZero K] [IsAlgClosed K] in
theorem ord (hz : f.rootMultiplicity z = p) : (border P).rootMultiplicity z = 2*p := by
  rw [h.first,order_pow h.monic.ne_zero,hz]

omit [CharZero K] in
theorem shift_value {k : ℕ} (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (prev : ∀ j < i, Quiet P Q 512 j) (path : Shifts 2 3 4 k (center z P) (center z Q) U V)
    (hv : Value (center z P) (y K^p*center z Q) (2*k) 512 i v) :
    Value U (y K^p*V) (2*k) 512 i v := by
  have hm := Nat.mul_pos (by decide : 0 < 2) hk
  exact move (before prev h.tests.pos h.tests.monic h.tests.degree (by decide)
    hm (h.ord hz)) hm path hv

end Setup

end J2.Ten375
