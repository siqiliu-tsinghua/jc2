module

public import J2.UnitChart.Tree
public import J2.Cluster.Tree

/-! # Enumerating the multiplicities of all children of a chart with a unit source -/

@[expose] public section
noncomputable section
namespace J2.UnitChart
open Polynomial Residue Cluster

open GD Opposite

variable {K : Type*} [Field K] {P Q U V H : Plane K} {r s D c k a b d e l : ℕ}
variable [CharZero K] [IsAlgClosed K]

def possible (r s D c k : ℕ) : List Choice :=
  (choices r s D c k D).filter fun w =>
    (w.zero :: w.orders).all fun i =>
      decide (w.e*i < w.d) || Sieve.survives r s i w.d w.e i

theorem split (h : UnitChart P Q r s D c k)
    (w : Tie P Q r s k a b) (u : Cut r s D c k a b d e) (hlt : e < (r+s)*d)
    (hH : Split P Q H r s k a b) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) :
    ∃ L : Polynomial K, Orbits (unitLeading (col H)) L b ((col H).rootMultiplicity 0) ∧
      (⟨a,b,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ possible r s D c k := by
  obtain ⟨S,hc,_⟩ := h.clock w u hH
  obtain ⟨_,_,step,_,_⟩ := h.descend w u hlt hH hm
  have hs : Supported b k (col H) := fun _ => hH.column_class w.coprime
  obtain ⟨L,ho⟩ := hs.unit.orbits w.bp (unit_monic hc.nz).ne_zero
  rw [unit_order hc.nz] at ho
  have hd := (unit_degree hc.nz).trans (hH.degree w.bp)
  have ht : k = (col H).rootMultiplicity 0 + b*(masses L).sum := by
    rw [masses_total]; exact hd.symm.trans ho.total
  have small (z : K) : (col H).rootMultiplicity z < k :=
    lt_of_le_of_ne ((order_le_degree _ z).trans_eq (hH.degree w.bp)) (hm z)
  have hl := allocation (unit_clock hc) ho hd h.kp (fun z => by rw [unit_order hc.nz]; exact hm z)
  refine ⟨L,ho,List.mem_filter.mpr ⟨mem_choices step (divD u h.heavy step.step) ht
    (small 0) (hc.no_resonance 0) (fun _ => masses_pos ho.ne) (masses_sorted L) hl,?_⟩⟩
  simp only [Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  intro i hi
  obtain ⟨z,rfl⟩ : ∃ z : K, (col H).rootMultiplicity z = i := by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨0,rfl⟩
    obtain ⟨x,_,hx⟩ := realize hc.nz ho hi
    exact ⟨x,hx⟩
  rcases (hc.no_resonance z).lt_or_gt with h₀|h₀
  · exact .inl h₀
  exact .inr ((h.child w u hH z rfl h₀).survives le_rfl)

theorem forced (h : UnitChart P Q r s D c k) (ht : possible r s D c k = [])
    (hc : a.Coprime b) (he : b*((r+s)*D-c) = a*((r+s)*k-1)) :
    ∃ U V, Shifts r s c k P Q U V ∧ UnitChart U V r s D c k ∧ Tie U V r s k a b := by
  obtain ⟨U,V,l,m,f,g,path,h',t,u,h₀|⟨hlt,H,w,hm⟩⟩ := h.resolve
  · have hh := u.critical_eq h₀ h.bound (Nat.mul_pos (Nat.add_pos_left h.rp s) h.kp)
    have hk : 0 < (r+s)*k-1 := by
      have hl := Nat.le_mul_of_pos_right (r+s) h.kp
      have := h.left
      omega
    have hd : m*a = l*b := by
      apply Nat.mul_right_cancel hk
      rw [mul_assoc,← he,mul_left_comm,hh,mul_assoc,mul_left_comm]
    obtain ⟨rfl,rfl⟩ := reduced_unique t.ap t.coprime hc hd
    exact ⟨_,_,path,h',t⟩
  obtain ⟨_,_,hl⟩ := h'.split t u hlt w hm
  simp [ht] at hl

end J2.UnitChart
