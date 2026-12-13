module

public import J2.GD.Positive.Rigid
public import J2.Opposite.Labels

/-! # A finite cover of the positive orbit supports -/

@[expose] public section
namespace J2.Sieve
open Opposite

/-- Sorting one distinguished order back into an already sorted partition.
Keeping the definition exposed makes the enumeration kernel-reducible. -/
def insertOrder (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | x :: l => if x ≤ i then i :: x :: l else x :: insertOrder i l

theorem insert_perm (i : ℕ) (l : List ℕ) : (insertOrder i l).Perm (i :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    rw [insertOrder]
    split_ifs
    · exact .refl _
    exact (ih.cons x).trans (List.Perm.swap i x _)

theorem insert_sorted (i : ℕ) {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) :
    (insertOrder i l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertOrder]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp hs
    rw [insertOrder]
    split_ifs with hi
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_,hs⟩
      rcases List.mem_cons.mp hy with rfl|h
      · exact hi
      exact (hx _ h).trans hi
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_,ih hl⟩
    rcases List.mem_cons.mp ((insert_perm _ _).mem_iff.mp hy) with rfl|h
    · exact (lt_of_not_ge hi).le
    exact hx _ h

/-- First reserve the actual chosen order. Only its complement has to be partitioned. -/
def Edge.allocations (w : Edge) : List (ℕ × List ℕ) :=
  over (w.M/w.u) fun t =>
    let e := w.M-w.u*t
    if w.k ≤ t ∧ w.c*e < w.D then
      (partitions 1 1 ((w.M-w.B)/w.D-1) (t-w.k) (t-w.k)).map fun l =>
        (e,insertOrder w.k l)
    else []

def Edge.admits (w : Edge) (r s : ℕ) (l : List ℕ) (i : ℕ) : Bool :=
  decide (w.c*i < w.D) ||
    (decide (w.D < w.c*i) &&
      (terminal r s w.D w.c i ||
        (decide (¬ w.D.Coprime (GD.common w.M l) ∧ ¬ w.D.Coprime (GD.common w.B l)) &&
          gridTree r s i w.D w.c 0 1 i)))

def Edge.positive (w : Edge) (r s : ℕ) : List (ℕ × List ℕ) :=
  w.allocations.filter fun q => q.2.all (w.admits r s q.2)

def Candidate.positive (w : Candidate) : List (ℕ × List ℕ) :=
  w.shape.edge.positive w.shape.r w.shape.s

variable {M B u v D c k e : ℕ} {l : List ℕ}

theorem Edge.allocations_mem (hp : 0 < u) (he : M = e+u*l.sum) (hl : c*e < D)
    (hk : k ∈ l) (hs : l.Pairwise (· ≥ ·)) (hn : ∀ i ∈ l, 0 < i)
    (hd : l.length ≤ (M-B)/D) :
    (e,l) ∈ (Edge.mk M B u v D c k).allocations := by
  have hs₁ := (List.perm_cons_erase hk).sum_eq
  rw [List.sum_cons] at hs₁
  refine mem_over ((Nat.le_div_iff_mul_le hp).mpr (show l.sum*u ≤ M by rw [mul_comm]; omega)) ?_
  dsimp only
  rw [show M-u*l.sum = e by omega,ite_eq_left ⟨by omega,hl⟩]
  have he' : l.sum-k = (l.erase k).sum := by omega
  rw [he']
  refine List.mem_map.mpr ⟨l.erase k,mem_partitions (List.Pairwise.erase k hs) rfl
    (fun i hi => ⟨hn _ (List.mem_of_mem_erase hi),one_dvd _⟩) ?_ ?_,?_⟩
  · intro i hi
    have hh := (List.perm_cons_erase hi).sum_eq
    rw [List.sum_cons] at hh
    omega
  · rw [List.length_erase_of_mem hk]; omega
  · apply congrArg (Prod.mk e)
    exact List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => le_antisymm h₂ h₁)
      (insert_sorted k (List.Pairwise.erase k hs)) hs
      ((insert_perm _ _).trans (List.perm_cons_erase hk).symm)

end J2.Sieve

open scoped Classical
namespace J2
open Opposite Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {z : K} {L κ : Polynomial K} {r s M B g u v D c k i : ℕ}

omit [IsAlgClosed K] in
theorem Branch.row_zero (h : Branch P Q H z g r s M B u v D c k) :
    c*(row H).rootMultiplicity 0 < D := by
  obtain ⟨_,hs⟩ := h.row_clock
  apply lt_of_le_of_ne _ (hs.no_resonance 0)
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  rw [h.leading_left.unique h.crossing.top] at he
  rw [h.edge.sum]
  exact crossing_start_order h.crossing h.degrees.left_pos h.edge.slope h.homogeneous
    h.base_ne hp he h.edge.cast_weight

theorem Branch.admits (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ)
    (hi : i ∈ masses L) :
    (Sieve.Edge.mk M B u v D c k).admits r s (masses L) i = true := by
  obtain ⟨_,hs⟩ := h.row_clock
  obtain ⟨a,ha,he⟩ := ho.orders hs.nz hi
  have hn := hs.no_resonance a
  rw [he] at hn
  simp only [Sieve.Edge.admits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rcases hn.lt_or_gt with hl|hl
  · exact Or.inl hl
  have h' := h.reroot ha he hl
  refine Or.inr ⟨hl,?_⟩
  by_cases hc : D.Coprime (GD.common M (masses L)) ∨ D.Coprime (GD.common B (masses L))
  · exact Or.inl (h'.all_terminal ho hc)
  exact Or.inr ⟨not_or.mp hc,h'.chart.gridTree (grid_one _) (grid_one _) le_rfl⟩

theorem Branch.positive (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ)
    (hz : L.rootMultiplicity (z^u) = k) :
    ((row H).rootMultiplicity 0,masses L) ∈
      (Sieve.Edge.mk M B u v D c k).positive r s := by
  obtain ⟨_,hs⟩ := h.row_clock
  refine List.mem_filter.mpr ⟨Sieve.Edge.allocations_mem h.edge.up ?_ h.row_zero ?_
    (masses_sorted L) (fun _ hi => masses_pos ho.orbits.ne hi) ?_,
    List.all_eq_true.mpr (fun _ hi => h.admits ho hi)⟩
  · rw [masses_total,← ho.orbits.total,GD.unit_degree hs.nz,h.row_degree]
  · exact (masses_mem L).mpr
      ⟨z^u,(GD.root_mem ho.orbits.ne).mpr (by rw [hz]; exact h.edge.kp),hz⟩
  · rw [masses,List.length_insertionSort,List.length_map,Finset.length_toList]
    exact ho.count

end J2
