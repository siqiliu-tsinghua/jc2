module

public import J2.Eighteen.Quadratic.Closed
public import J2.Eighteen.Quadratic.LowEnd
public import J2.Eighteen.Quadratic.PlusEnd
public import J2.Eighteen.Quadratic.MinusEnd

/-! # Exclusion of the 17/13 direction by weighted projective reduction -/

@[expose] public section
noncomputable section
namespace J2.Eighteen.Quadratic
open Check Check.Lanes

variable {K : Type*} [Field K] {σ : ℕ → K}

theorem collapsed [CharP K 101] (h : Zeroes σ constraints) (hx : value σ 379 = 0) :
    ∀ i ∈ indices, value σ i = 0 := by
  have hz := all_zero (closed h hx)
  have ht : value σ 577 = eval σ solvedT := (assigned h hx) _ List.mem_cons_self
  rw [← eval_remove (hz 373 (by decide)),← eval_remove (hz 367 (by decide)),
    ← eval_remove (hz 359 (by decide))] at ht
  have hg : indices ⊆ 379::577::residualSlots := by decide +kernel
  intro i hi
  rcases List.mem_cons.mp (hg hi) with rfl|hi'
  · exact hx
  rcases List.mem_cons.mp hi' with rfl|hi''
  · exact ht
  exact hz _ hi''

theorem trivial [CharP K 101] (h : Zeroes σ constraints) :
    ∀ i ∈ indices, value σ i = 0 := by
  by_cases hx : value σ 379 = 0
  · exact collapsed h hx
  obtain ⟨τ,ht,he⟩ := h.normalize homogeneous (by decide) (by decide) hx
  exfalso
  rcases orientation ht with hp|hm
  · exact Plus.exclude ht he hp
  exact Minus.exclude ht he hm

theorem exclude [CharZero K] [IsAlgClosed K] (h : Data σ) : False := by
  obtain ⟨A,ha,ρ,hz,i,hi,hn⟩ := (conditions h).project (by decide : Nat.Prime 101)
    homogeneous ⟨379,by decide,h.top⟩
  exact hn (trivial hz i hi)

end J2.Eighteen.Quadratic
