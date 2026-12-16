module

public import J2.Check.Parameter

/-! # Projective specialization of bilinear systems with integral leading terms -/

@[expose] public section
noncomputable section
namespace J2.Check

open Good IsLocalRing

/-- A finite selection of the rows of a system. -/
def restrictRows (S : System) (rs : List (ℕ × ℕ)) : System :=
  fun i j => if (i,j) ∈ rs then S i j else []

def plain (S : System) (rs : List (ℕ × ℕ)) : List Sum :=
  rs.map fun (i,j) => expand [] 1 (S i j)

variable {K : Type*} [Field K] {σ : ℕ → K} {O : ValuationSubring K}
  {S : System} {rs : List (ℕ × ℕ)} {l t : List ℕ} {w : ℕ → ℕ} {k : ℕ}

theorem Solution.plain (h : Solution σ S) (rs : List (ℕ × ℕ)) :
    Zeroes σ (Check.plain S rs) := by
  intro f hf
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hf
  rw [(start σ).expand,h i j,mul_zero]

theorem Zeroes.restrictRows (h : Zeroes σ (plain S rs)) :
    Solution σ (Check.restrictRows S rs) := by
  intro i j
  unfold Check.restrictRows
  split
  · rename_i hij
    have ht := h _ (List.mem_map_of_mem (a := (i,j)) hij)
    simpa only [(start σ).expand,Nat.cast_one,one_mul] using ht
  simp [rowValue]

/-- The nonzero positive-weight coordinates are rescaled together. Integral
    coordinates of weight zero keep their prescribed residues. -/
theorem Solution.projectRows [IsAlgClosed K] (h : Solution σ S)
    (hp : ∀ x ∈ t ++ l, Nat.Prime x)
    (ht : ∀ x ∈ t, w x = 0 ∧ value σ x ∈ O)
    (hl : ∀ x ∈ l, 0 < w x)
    (hg : ∀ f ∈ Check.plain S rs, sameWeight (t ++ l) w k f = true)
    (hn : ∃ i ∈ l, value σ i ≠ 0) :
    ∃ ρ : ℕ → ResidueField O, Solution ρ (restrictRows S rs) ∧
      (∀ x ∈ t, Red O (value σ x) (value ρ x)) ∧ ∃ i ∈ l, value ρ i ≠ 0 := by
  classical
  let I := {i // i ∈ l}
  let _ : Fintype I := Fintype.ofFinset l.toFinset (fun _ => List.mem_toFinset)
  obtain ⟨d,_,hd,i,hi⟩ := Good.weighted O (fun i : I => value σ i.val)
    (fun i => w i.val) (fun i => hl _ i.property)
    (by obtain ⟨j,hj,hv⟩ := hn; exact ⟨⟨j,hj⟩,hv⟩)
  have integral (x : ℕ) (hx : x ∈ t ++ l) : value σ x*d^w x ∈ O := by
    rcases List.mem_append.mp hx with h₁|h₁
    · rw [(ht _ h₁).1,pow_zero,mul_one]
      exact (ht _ h₁).2
    exact hd ⟨x,h₁⟩
  let τ : ℕ → O := fun x => if hx : x ∈ t ++ l then ⟨_,integral x hx⟩ else 0
  have he (x : ℕ) (hx : x ∈ t ++ l) :
      value (O.subtype ∘ τ) x = value σ x*d^w x := by
    rw [value_prime _ (hp x hx),Function.comp_apply,show τ x = _ from dite_eq_left hx]
    rfl
  refine ⟨residue O ∘ τ,Zeroes.restrictRows ?_,?_,i.val,i.property,?_⟩
  · intro f hf
    have hv := sameWeight_eval he (hg f hf) (h.plain rs f hf)
    have hz : eval τ f = 0 := O.subtype_injective (by rw [map_eval,map_zero,hv])
    rw [← map_eval,hz,map_zero]
  · intro x hx
    have hv := he x (List.mem_append_left _ hx)
    rw [(ht x hx).1,pow_zero,mul_one,← map_value] at hv
    exact ⟨value τ x,hv,map_value _ _ _⟩
  have hu := he i.val (List.mem_append_right _ i.property)
  rw [← map_value,hi] at hu
  have hv : value τ i.val = 1 := O.subtype_injective (by rw [map_one,hu])
  rw [← map_value,hv,map_one]
  exact one_ne_zero

end J2.Check
