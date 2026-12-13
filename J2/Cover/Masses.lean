module

public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # Reading the list of all large poles from a position polynomial -/

@[expose] public section
noncomputable section
namespace J2.Cover
open Polynomial

open Opposite

variable {K : Type*} [Field K] [CharZero K] {f L : Polynomial K} {e : ℕ}

/-- Select every nonzero pole above a given multiplicity, without choosing one
of the repeated entries in the sorted list of masses. -/
theorem large (h : Orbits f L 1 e) (l : ℕ) :
    ∃ xs : List K, (0::xs).Nodup ∧
      xs.length = ((masses L).map (fun i => if l < i then 1 else 0)).sum ∧
      (∀ z ∈ xs, f.rootMultiplicity z ∈ masses L ∧ l < f.rootMultiplicity z) ∧
      ∀ z : K, z ≠ 0 → z ∉ xs → f.rootMultiplicity z ≤ l := by
  classical
  let t := L.roots.toFinset.filter (fun z => l < L.rootMultiplicity z)
  have ht (a : K) : a ∈ t ↔ l < L.rootMultiplicity a := by
    rw [Finset.mem_filter,GD.root_mem h.ne,and_iff_right_of_imp (fun h => (Nat.zero_le _).trans_lt h)]
  have h₀ : (0:K) ∉ t := by
    rw [ht,rootMultiplicity_eq_zero h.nz]
    exact Nat.not_lt_zero _
  refine ⟨t.toList,List.nodup_cons.mpr ⟨by simpa using h₀,Finset.nodup_toList _⟩,?_,?_,?_⟩
  · rw [Finset.length_toList,masses_sum,Finset.sum_boole,Nat.cast_id]
  · intro z hz
    rw [Finset.mem_toList] at hz
    have hn : z ≠ 0 := fun he => h₀ (he ▸ hz)
    rw [h.order hn,pow_one]
    exact ⟨(masses_mem L).mpr ⟨z,(Finset.mem_filter.mp hz).1,rfl⟩,(ht z).mp hz⟩
  intro z hn he
  rw [Finset.mem_toList,ht] at he
  rw [h.order hn,pow_one]
  exact le_of_not_gt he

end J2.Cover
