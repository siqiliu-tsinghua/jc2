module

public import J2.TwinTwelve.Equations
public import J2.Check.FactorRow

/-! # The leading quadratic and cubic on the sevenfold orbit -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open Check TwinTwelve TwinTwelve.Finite

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

structure Crest (P Q : Plane K) : Prop where
  p : entry P 4 7 = -2
  s : entry P 8 6 = 1
  q : entry Q 4 11 = -3
  r : entry Q 8 10 = 3
  t : entry Q 12 9 = -1

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem crest_rows [CharZero K] {σ : ℕ → K} (h : Exact 1 4 3 σ) :
    value σ (tag 2 4 7) = -2 ∧ value σ (tag 2 8 6) = 1 ∧
    value σ (tag 3 4 11) = -3 ∧ value σ (tag 3 8 10) = 3 ∧ value σ (tag 3 12 9) = -1 := by
  rcases h.mid with hz|hz
  · have ha : eval σ (form (tag 2 4 7,1,[])) = 0 := by simp [eval_form,eval,hz]
    have hb := (once _ ha).simpleRow (h.rows 3 18) 1 1 32 (tag 3 4 11,1,[]) (by decide +kernel)
    have hc := ((once _ hb).cons ha).simpleRow (h.rows 11 16) 1 1 96 (tag 3 12 9,1,[])
      (by decide +kernel)
    exact (h.last (by simpa [eval_form,eval] using hc)).elim
  have ha : eval σ (form (tag 2 4 7,1,[(1,-2)])) = 0 := by
    simp [eval_form,eval,hz,value_one]
  have h₀ := once _ ha
  have h₁ := h₀.simpleRow (h.rows 3 18) 1 1 32 (tag 3 4 11,1,[(1,-3)]) (by decide +kernel)
  have h₂ := (h₀.cons h₁).simpleRow (h.rows 7 17) 1 1 32 (tag 3 8 10,2,[(1,3),(tag 2 8 6,3)])
    (by decide +kernel)
  have h₃ := (h₀.cons h₂).simpleRow (h.rows 15 15) 2 1 (-48)
    (tag 3 12 9,2,[(tag 2 8 6,-1),(tag 2 8 6*tag 2 8 6,-1)]) (by decide +kernel)
  have h₄ := (((h₀.cons h₁).cons h₂).cons h₃).powerRow (h.rows 11 16) 2 2 1 48
    (tag 2 8 6,1,[(1,1)]) (by decide +kernel)
  change value σ (tag 2 4 7) = -2 at hz
  simp only [eval_form,eval,value_one,value_mul,Int.cast_one,Int.cast_neg,Int.cast_ofNat,
    Nat.cast_one,Nat.cast_ofNat,one_mul,mul_one,add_zero,sub_eq_zero] at h₁ h₂ h₃ h₄
  rw [← h₄] at h₂ h₃
  exact ⟨hz,h₄.symm,h₁.symm,by linear_combination -h₂/2,by linear_combination -h₃/2⟩

theorem crest [CharZero K] (h : Scaled 1 4 3 P Q J L N a b c) : Crest P Q := by
  have hh := crest_rows (exact_of h (by decide) (by decide) 0 0)
  simp (disch := decide) only [read_tag,ite_true,ite_false,Nat.reduceEqDiff] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2⟩

end J2.SevenReturn
