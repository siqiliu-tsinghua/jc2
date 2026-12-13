module

public import J2.Path.Charts

/-! # Finite lists of intermediate sides with their accumulated steps -/

@[expose] public section
namespace J2

theorem denominator_pos {D c : ℕ} (h : 0 < D) : 0 < denominator D c :=
  Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ h)

namespace Sieve

/-- The right endpoint, direction and step after a positive side. -/
structure Vertex where
  M : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  step : ℕ
  deriving DecidableEq, Repr

def Edge.vertex (w : Edge) : Vertex := ⟨w.M,w.B,w.u,w.v,denominator w.D w.c⟩

structure Route where
  endpoint : ℕ
  step : ℕ
  sides : List (Vertex × List ℕ)
  deriving DecidableEq, Repr

def Route.prepend (next : Vertex) (l : List ℕ) (z : Route) : Route :=
  {z with sides := (next,l)::z.sides}

def sideOrders (r s M B p u v D c l d : ℕ) :=
  let j := (M-B)/D
  (Opposite.partitions d 1 j l l).filter fun t =>
    GD.coeffDegree c D u p j t && t.all ((Edge.mk M B u v D c 0).admits r s t) &&
      Cluster.good r s D c p t

def extendAt (r s : ℕ) (w : Vertex) (M B : ℕ) (tail : Vertex → List Route) : List Route :=
  let l := (M-w.M).gcd (B-w.B)
  let u := (M-w.M)/l
  let v := (B-w.B)/l
  let D := u*B-v*M
  let c := u-v
  if w.M < M ∧ w.B < B ∧ v*w.u < u*w.v ∧ v < u ∧ u ≤ D ∧ D ∣ M-B ∧ w.step ∣ l then
    let h := Vertex.mk M B u v (w.step.lcm (denominator D c))
    let t := sideOrders r s M B w.M u v D c l w.step
    t.flatMap fun orders => (tail h).map (Route.prepend h orders)
  else []

/-- The recursion parameter bounds only the remaining change in height. -/
def routes (r s A b : ℕ) : ℕ → Vertex → List Route
  | 0, w => if w.B = b ∧ w.step ∣ b then [⟨w.M,w.step,[]⟩] else []
  | fuel+1, w =>
    if ¬ w.step ∣ b then [] else if w.B = b then [⟨w.M,w.step,[]⟩] else
      over ((b-w.B)/w.step) fun y =>
        if y = 0 then [] else
          over ((A-w.M)/w.step) fun x =>
            extendAt r s w (w.M+w.step*x) (w.B+w.step*y) (routes r s A b fuel)

def Candidate.routes (w : Candidate) (b : ℕ) :=
  Sieve.routes w.shape.r w.shape.s (w.g-b) b (b-w.shape.edge.B) w.shape.edge.vertex

end Sieve

open Sieve Opposite
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {r s g M B p q u v l D c d i j : ℕ} {L κ : Polynomial K}

namespace PositiveSide

theorem inherited_orders (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ)
    (hd : Inherited P r i j d) (hij : v*i < u*j) :
    ∀ m ∈ masses L, d ∣ m := by
  obtain ⟨_,_,ha,_,he,_⟩ := h.powers
  intro m hm
  obtain ⟨z,_,hz⟩ := ho.orders h.row_ne hm
  apply hd.order (later_mixed h.up' hij) h.first he ha h.nz
    (μ := fun F => ((row F).rootMultiplicity z:ℤ)) (scales_root z)
  rw [hz]

theorem side_mem (h : PositiveSide P Q H r s g M B p q u v l D c)
    (ho : GD.Positions c D u ((M-B)/D) p (row H) L κ)
    (hd : Inherited P r i j d) (hij : v*i < u*j) :
    d ∣ l ∧ masses L ∈ sideOrders r s M B p u v D c l d := by
  have ht := h.inherited_orders ho hd hij
  have he := (masses_total L).trans (h.length ho)
  obtain ⟨_,hs⟩ := h.clock
  unfold sideOrders
  refine ⟨he ▸ List.dvd_sum ht,List.mem_filter.mpr ⟨mem_partitions (masses_sorted _) he
    (fun m hm => ⟨masses_pos ho.orbits.ne hm,by rw [one_mul]; exact ht m hm⟩)
    (fun m hm => (List.single_le_sum (fun _ _ => Nat.zero_le _) m hm).trans_eq he) ?_,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ho.coeffDegree hs,
      List.all_eq_true.mpr (fun _ => h.admits ho)⟩,h.good ho⟩⟩⟩
  rw [masses,List.length_insertionSort,List.length_map,Finset.length_toList]
  exact ho.count

end PositiveSide
end J2
