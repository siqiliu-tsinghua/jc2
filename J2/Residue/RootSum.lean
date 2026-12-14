module

public import J2.Residue.AllRoots
public import J2.Opposite.Masses

/-! # The residue sum over a whole polynomial column -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]
    {P Q : Plane K} {f : Polynomial K} {r m N i : ℕ} {c v : K}

open scoped Classical in
/-- A finite sum over the actual distinct roots. The order of each root
fixes the local degree and no choice of ordering is needed. -/
theorem AtIndex.root_sum (h : AtIndex P Q (r*m) N i v)
    (hb : border P = C c*f^r) (hc : c ≠ 0) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i < N) :
    ∃ w : K → K, (∑ z ∈ f.roots.toFinset, w z) = v ∧
      ∀ z, f.IsRoot z → Value (center z P) (center z Q) (r*f.rootMultiplicity z) N i (w z) := by
  have ht : (f.roots.toFinset.toList.map (fun z => f.rootMultiplicity z)).sum = m := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,GD.degree_sum,hd]
  obtain ⟨w,he,hw⟩ := h.all_roots hb hc hf hd hr hm hi (Finset.nodup_toList _) (by
    intro z hz
    exact (GD.root_mem hf.ne_zero).mp (Finset.mem_toList.mp hz)) ht
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at he
  exact ⟨w,he,fun z hz => hw _ (by
    rw [Finset.mem_toList,Multiset.mem_toFinset,mem_roots hf.ne_zero]; exact hz)⟩

end J2.Residue
