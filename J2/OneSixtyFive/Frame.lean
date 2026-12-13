module

public import J2.OneSixtyFive.SevenRows
public import J2.Check.Block

/-! # Normalized input and supplementary moment equations -/

@[expose] public section
namespace J2.OneSixtyFive.Seven
open Check

/-- The leading coefficients are one. The next horizontal coefficient
is either zero or normalized to one by rescaling the parameter. -/
structure LeadingFrame {K : Type*} [Field K] (σ : ℕ → K) : Prop where
  solution : Solution σ system
  first : value σ (tag 0 42 0 21) = 1
  second : value σ (tag 48 70 0 35) = 1
  either : value σ (tag 0 42 2 16) = 0 ∨ value σ (tag 0 42 2 16) = 1
  last : value σ (tag 0 42 8 1) ≠ 0

structure Frame {K : Type*} [Field K] (σ : ℕ → K) : Prop extends LeadingFrame σ where
  next : value σ (tag 0 42 0 22) ≠ 0

def extra : System := fun i j =>
  if i = 100 then [(tag 96 26 4 4,1,1)]
  else if i = 101 then [(tag 96 26 4 3,tag 144 40 8 1,1),
    (tag 96 26 5 1,tag 144 40 7 3,-1)]
  else system i j

variable {K : Type*} [Field K] {σ : ℕ → K}

theorem Frame.extra (h : Frame σ) (ha : value σ (tag 96 26 4 4) = 0)
    (hb : value σ (tag 96 26 4 3)*value σ (tag 144 40 8 1) =
      value σ (tag 96 26 5 1)*value σ (tag 144 40 7 3)) :
    Solution σ Seven.extra := by
  intro i j
  unfold Seven.extra
  split
  · simp [rowValue,ha]
  split
  · simp [rowValue,hb]
  · exact h.solution i j

theorem LeadingFrame.start₀ (h : LeadingFrame σ) (he : value σ (tag 0 42 2 16) = 0) :
    Holds σ [(67,1,[(1,1)]),(331,1,[(1,1)]),(73,1,[])] := by
  change value σ 73 = 0 at he
  have hu : value σ 67 = 1 := h.first
  have hv : value σ 331 = 1 := h.second
  simp [Holds,eval_form,eval,value_one,he,hu,hv]

theorem LeadingFrame.start₁ (h : LeadingFrame σ) (he : value σ (tag 0 42 2 16) = 1) :
    Holds σ [(67,1,[(1,1)]),(331,1,[(1,1)]),(73,1,[(1,1)])] := by
  change value σ 73 = 1 at he
  have hu : value σ 67 = 1 := h.first
  have hv : value σ 331 = 1 := h.second
  simp [Holds,eval_form,eval,value_one,he,hu,hv]

end J2.OneSixtyFive.Seven
