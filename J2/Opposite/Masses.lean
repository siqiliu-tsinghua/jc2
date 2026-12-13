module

public import J2.Opposite.Count

/-! # A finite list of representative orders with their actual multiplicities -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.Opposite

variable {K : Type*} [Field K] {L : Polynomial K} {a : ℕ}

def masses (L : Polynomial K) : List ℕ :=
  (L.roots.toFinset.toList.map (fun z => L.rootMultiplicity z)).insertionSort (· ≥ ·)

theorem masses_sorted (L : Polynomial K) : (masses L).Pairwise (· ≥ ·) :=
  List.pairwise_insertionSort _ _

theorem masses_mem (L : Polynomial K) :
    a ∈ masses L ↔ ∃ z ∈ L.roots.toFinset, L.rootMultiplicity z = a := by
  rw [masses,(List.perm_insertionSort _ _).mem_iff,List.mem_map]
  simp only [Finset.mem_toList]

theorem masses_sum (L : Polynomial K) (φ : ℕ → ℕ) :
    ((masses L).map φ).sum = ∑ z ∈ L.roots.toFinset, φ (L.rootMultiplicity z) := by
  rw [masses,((List.perm_insertionSort _ _).map φ).sum_eq,List.map_map,
    ← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

theorem masses_total [IsAlgClosed K] (L : Polynomial K) : (masses L).sum = L.natDegree := by
  simpa using (masses_sum L id).trans (GD.degree_sum L)

theorem masses_pos (h : L ≠ 0) (ha : a ∈ masses L) : 0 < a := by
  obtain ⟨z,hz,rfl⟩ := (masses_mem L).mp ha
  exact (GD.root_mem h).mp hz

end J2.Opposite
