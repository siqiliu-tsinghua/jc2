module

public import J2.GD.Jet.Nodes

/-! # Multiplicity profiles of all clock roots, with zeroes allowed -/

@[expose] public section
namespace J2.GD
open Polynomial

def profiles : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, s => if s = 0 then [[]] else []
  | n+1, m, s =>
    (List.range (min m s+1)).flatMap fun i => (profiles n i (s-i)).map (i :: ·)

theorem mem_profiles {v : List ℕ} {n m s : ℕ} (hn : v.length = n)
    (ho : v.Pairwise (· ≥ ·)) (hm : ∀ i ∈ v, i ≤ m) (hs : v.sum = s) :
    v ∈ profiles n m s := by
  induction v generalizing n m s with
  | nil =>
    simp only [List.length_nil] at hn
    simp only [List.sum_nil] at hs
    simp [← hn,← hs,profiles]
  | cons a v ih =>
    rw [List.length_cons] at hn
    rw [List.sum_cons] at hs
    rw [List.pairwise_cons] at ho
    have ha := hm _ List.mem_cons_self
    rw [← hn,profiles]
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨v,ih rfl ho.2 ho.1 (by omega),rfl⟩⟩

variable {K : Type*} [Field K] {m n d s k l : ℕ} {f : Polynomial K} {xs : List K}

theorem Nodes.profile (h : Nodes m n d f xs) (hd : l+1 = d)
    (hs : s + f.rootMultiplicity 0 = f.natDegree) (hm : ∀ z, f.rootMultiplicity z ≤ k) :
    orders f xs ∈ profiles l k s := by
  apply mem_profiles _ h.sorted _ (Nat.add_right_cancel (h.total.trans hs.symm))
  · rw [orders,List.length_map]
    exact Nat.add_right_cancel (h.length.trans hd.symm)
  · intro i hi
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact hm z

end J2.GD
