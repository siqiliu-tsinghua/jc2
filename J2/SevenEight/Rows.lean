module

public import J2.SevenEight.Inputs

/-! # Reading the sparse source and the two extra boundary equations -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Check

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}
    {σ : ℕ → K}

def poly (σ : ℕ → K) : List Item → Plane K
  | [] => 0
  | (a,b,z,r,l)::s => C ((z:K)*value σ a*value σ b)*(x K^r*y K^l) + poly σ s

theorem select_read (σ : ℕ → K) (i j : ℕ) (l : List Item) :
    rowValue σ (select i j l) = entry (poly σ l) i j := by
  induction l with
  | nil => simp [select,poly,rowValue,entry]
  | cons t s ih =>
    obtain ⟨a,b,z,r,l⟩ := t
    rw [select,poly,entry_add,entry_monomial,← ih]
    split <;> simp [rowValue]

set_option maxHeartbeats 3400000 in
theorem poly_eval (σ : ℕ → K) (a u v w b c t : ℕ) :
    poly σ (terms a u v w b c t) =
      -(y K*source (value σ a) (value σ b) (value σ c) (value σ t)
        (moveY (bend (value σ u) (value σ v) (value σ w)))) := by
  simp only [terms,poly,value_mul,value_pow,value_one]
  simp only [source,moveY,bend,map_mul,map_neg,map_pow,map_one,map_add,along_X,along_C,
    Int.cast_ofNat,Int.cast_neg,map_ofNat,Int.cast_one]
  ring

theorem Frame.equations (h : Frame P Q a u v w b c t) :
    Solution (inputs P Q a u v w b c t) system := by
  let σ := inputs P Q a u v w b c t
  have h₁ : value σ quad = u := read_param 0
  have h₂ : value σ cube = v := read_param 1
  have h₃ : value σ quart = w := read_param 2
  have h₄ : value σ slope = b := read_param 3
  have h₅ : value σ intercept = c := read_param 4
  have h₆ : value σ last = t := read_param 5
  intro i j
  change rowValue σ _ = _
  rw [system]
  split
  · change rowValue (inputs P Q a u v w b c t) _ = _
    simp only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,
      Int.cast_ofNat,value_one,read_p 2 1 (by decide) (by decide),
      read_p 0 2 (by decide) (by decide),h.mid]
    rw [h₁]
    ring
  split
  · change rowValue (inputs P Q a u v w b c t) _ = _
    simp only [rowValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,
      Int.cast_neg,value_one,read_p 4 0 (by decide) (by decide),
      read_p 0 2 (by decide) (by decide),value_pow,h.base]
    rw [h₁]
    ring
  rw [row_append,local_row h.grids.1 h.grids.2,select_read,poly_eval,
    h₁,h₂,h₃,h₄,h₅,h₆,read_lead,h.eqn,← entry_add,add_neg_cancel]
  simp [entry]

end J2.SevenEight
