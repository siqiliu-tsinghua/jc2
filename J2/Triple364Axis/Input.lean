module

public import J2.Cover.Full
public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Table
public import J2.Cover.Representatives
public import J2.Cover.Recover
public import J2.Poles.Triple
public import J2.Poles.GroupMoments

/-! # The two degree 364 branches on the cubic cover -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

open RatioMoment MomentOrder

def pattern (L : K[X]) :=
  Opposite.masses L = [3,3,1,1,1] ∨ Opposite.masses L = [3,3,3] ∨
  Opposite.masses L = [4,3,1,1] ∨ Opposite.masses L = [4,4,1]

structure Setup (P Q : Plane K) (f L : K[X]) (J : K) : Prop
    extends Face 3 4 7 4 28 P Q f J where
  orbit : Orbits f L 3 1
  orders : pattern L
  cp : Cover.Character 7 3 21 P
  cq : Cover.Character 7 3 28 Q
  tests : Control P Q 84 21 28

variable [IsAlgClosed K]

theorem input (g : Branch P Q H z 91 3 4 63 28 7 3 7 4 k) (hk : k = 3 ∨ k = 4) :
    ∃ P Q : Plane K, ∃ f L J a, Setup P Q f L J ∧ f.rootMultiplicity a = k := by
  obtain ⟨P,Q,R,J,h,hp,hq⟩ := Cover.full g (γ := 10) rfl rfl
  obtain ⟨L,_,ho,hz⟩ := g.positions
  have ht := g.column_positions ho
  have hw := of_table h.table (by decide) (by decide) h.toFace.source (by decide)
    (E' := 819) (F' := 1092) rfl rfl (by decide) (by decide : 0 < 1) 1
  obtain ⟨a,_,ha,_⟩ := Cover.orbit g
  refine ⟨P,Q,_,L,J,a,⟨h.toFace,?_,?_,hp,hq,by simpa only [pow_one] using hw⟩,ha a rfl⟩
  · obtain ⟨hl,hu⟩ := Cover.positive_zero g
    have hh := ht.order_zero
    rw [show 28-3*L.natDegree = 1 by omega] at ht
    exact ht
  have hx := g.corners ho hz
  have hh : ((Sieve.Edge.mk 63 28 7 3 7 4 k).corners 3 4).all (fun t =>
      decide (t.2 = [3,3,1,1,1] ∨ t.2 = [3,3,3] ∨ t.2 = [4,3,1,1] ∨ t.2 = [4,4,1])) = true := by
    rcases hk with rfl|rfl <;> decide +kernel
  unfold pattern
  exact of_decide_eq_true (List.all_eq_true.mp hh _ hx)

namespace Setup

variable (h : Setup P Q f L J)
include h

omit [IsAlgClosed K] in
theorem mass (hz : 0 < f.rootMultiplicity z) :
    f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 3 ∨ f.rootMultiplicity z = 4 := by
  by_cases he : z = 0
  · rw [he,h.orbit.order_zero]; simp
  rw [h.orbit.order he] at hz ⊢
  have hh := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.orbit.ne).mpr hz,rfl⟩
  rcases h.orders with hr|hr|hr|hr <;> simp [hr] at hh <;> omega

omit [CharZero K] [IsAlgClosed K] in
theorem ord (hz : f.rootMultiplicity z = k) : (border P).rootMultiplicity z = 3*k := by
  rw [h.first,order_pow h.monic.ne_zero,hz]

theorem light (hi : i ≤ 10) (hv : Value (center z P) (G*center z Q) 3 128 i v) : v = 0 := by
  have hs : RationalSource P Q 21 28 4 := by
    simpa using h.toFace.source.single.denominator (show 0 < 1 by decide)
  exact ratio_light (hs.centered z) (by omega) (l := 3) (by decide) (by omega) (by decide) le_rfl hv

theorem law (hz : f.rootMultiplicity z = 3) (hv : Value (center z P) (center z Q) 9 128 9 v) :
    TripleLaw J (amplitude f 3 z) v := by
  obtain ⟨G,hG,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hG
  rw [amplitude_factor hG]
  exact triple_value (h.chart hz (by decide)) h.first h.second (h.centered z)
    (by decide) rfl rfl (by decide +kernel) (by decide) hG hn hv

end Setup

end J2.Triple364Axis
