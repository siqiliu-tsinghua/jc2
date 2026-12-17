module

public import J2.Check.Lanes.Substitution

/-! # Check a simultaneous substitution directly against packed coefficient arrays -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

/-- The table stores the negative of each expanded row. This avoids lifting
    the packed bytes back to a sparse sum just to negate it. -/
def compress (p x y n : ℕ) (db : Assignments) : List Check.Sum → List Codes → Bool
  | _, [] => true
  | [], _::_ => false
  | f::fs, g::gs => vanish p (merge (expand p x y db n f) (loadBase 256 g)) &&
      compress p x y n db fs gs

variable {K : Type*} [Field K] {σ : ℕ → K} {p x y n : ℕ} [CharP K p]
    {db : Assignments} {fs : List Check.Sum} {cs : List Codes}

theorem Assigned.compressed (h : Assigned σ db) (hp : 0 < p) (hq : p ≤ 256)
    (hf : Zeroes σ fs) (he : compress p x y n db fs cs = true) :
    ∀ g ∈ cs, Means σ (value σ x) (value σ y) (loadBase 256 g) 0 := by
  induction cs generalizing fs with
  | nil => simp
  | cons g cs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      rw [compress,Bool.and_eq_true] at he
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · obtain ⟨t,ht⟩ := load_base_ok σ (value σ x) (value σ y) 256 b
        have hv := ((h.expand hp x y n f).add ht).zero_byte hq he.1
        rw [hf f List.mem_cons_self,zero_add] at hv
        exact hv ▸ ht
      exact ih (fs := fs) (fun q hq => hf q (List.mem_cons_of_mem _ hq)) he.2 _ hb

theorem compressed_false (hq : p ≤ 256)
    (h : ∀ g ∈ cs, Means σ (value σ x) (value σ y) (loadBase 256 g) 0)
    {ws : List Codes} (he : bezout p (cs.map (loadBase 256)) ws = true) : False := by
  apply bezout_false (σ := σ) (x := value σ x) (y := value σ y) hq _ he
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact h _ hg

end J2.Check.Lanes
