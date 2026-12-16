module

public import J2.WideTriple.Place

/-! # Weighted specialization for the four differential equations -/

@[expose] public section
noncomputable section
namespace J2.WideTriple
open Check Good IsLocalRing Direct Polynomial

variable {K : Type*} [Field K] {σ : ℕ → K} {O : ValuationSubring K}
    {k p m : ℕ} {g c d e : K} {u : ResidueField O}

/-- Positive-weight slots, including the nonzero source factor d₀,
    and the finite list of differential equations to be retained. -/
structure Table where
  coords : List (ℕ × ℕ)
  rows : List (ℕ × ℕ)

namespace Table

def slots (t : Table) := t.coords.map Prod.fst
def weight (t : Table) (x : ℕ) := (t.coords.lookup x).getD 0
def equations (t : Table) (k : ℕ) := restrictRows (Direct.test k) t.rows

def valid (t : Table) (k : ℕ) :=
  ((tips k ++ t.slots).all fun x => decide x.Prime) &&
  ((tips k).all fun x => t.weight x == 0) &&
  (t.slots.all fun x => 0 < t.weight x) &&
  t.slots.contains (label 96) &&
  (plain (Direct.test k) t.rows).all (sameWeight (tips k ++ t.slots) t.weight 2)

variable {t : Table}

theorem reduce [IsAlgClosed K] [CharP (ResidueField O) p]
    (h : Solution σ (Direct.test k)) (hs : value σ (label 96) ≠ 0)
    (hl : Leading k σ) (hg : Red O (value σ (label (32+(2*k+1)))) u)
    (hp : ¬ p ∣ 2*k) (hq : ¬ p ∣ 4*k+1) (hr : ¬ p ∣ 6*k+2)
    (hv : t.valid k = true) :
    ∃ ρ : ℕ → ResidueField O, Solution ρ (t.equations k) ∧
      value ρ (label (32+(2*k+1))) = u ∧ ∃ i ∈ t.slots, value ρ i ≠ 0 := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.contains_iff_mem] at hv
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hv
  have hi := hl.integral hg hp hq hr
  obtain ⟨ρ,hρ,hu,hn⟩ := h.projectRows h₁ (fun x hx => ⟨h₂ x hx,hi x hx⟩)
    h₃ h₅ ⟨_,h₄,hs⟩
  exact ⟨ρ,hρ,(hu _ List.mem_cons_self).unique hg,hn⟩

end Table

end J2.WideTriple
