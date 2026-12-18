module

public import J2.Fold.Reduction
public import J2.SevenPair.Leading
public import J2.Check.Monic

/-! # The same three leading gaps as the 3 to 5 sevenfold column -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Check Good IsLocalRing OneSixtyFive.Seven

variable {K : Type*} [Field K] {F G : Series K} {m : ℕ}

structure CornerData (F G : Series K) : Prop extends Head (k := 10) 3 5 F G where
  width : ∀ i, 4 < i → F i 0 = 0
  height : ∀ i, 7 < i → G i 0 = 0
  top : F 4 0 ≠ 0

namespace CornerData

def labels (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m
  | 2 => 83
  | 3 => 97
  | 4 => 103
  | _ => 0

def values (F : Series K) : ℕ → K
  | 83 => F 2 0
  | 97 => F 3 0
  | 103 => F 4 0
  | _ => 0

def gap (m k : ℕ) :=
  Check.remove 0 (Corner.step 3 5 (labels m) k (Corner.numerators 3 5 (labels m) 7))

def gaps (m : ℕ) := [gap m 9,gap m 8,gap m 7]

theorem label_values (h : CornerData F G) (hm : F 1 0 = value (values F) m) :
    ∀ i, value (values F) (labels m i) = F i 0 := by
  intro i
  rcases le_or_gt i 4 with hi|hi
  · interval_cases i
    · exact (value_one _).trans h.left.symm
    · exact hm.symm
    · exact value_prime _ (by decide : Nat.Prime 83)
    · exact value_prime _ (by decide : Nat.Prime 97)
    · exact value_prime _ (by decide : Nat.Prime 103)
  have he : labels m i = 0 := by unfold labels; split <;> omega
  simp [he,h.width i hi,value]

theorem gaps_zero (h : CornerData F G) (hm : F 1 0 = value (values F) m) :
    Zeroes (values F) (gaps m) := by
  have hh (a : ℕ) (ha : a+1 ≤ 10) (hb : 7 ≤ a) :
      Check.eval (values F) (gap m a) = 0 := by
    rw [gap,eval_remove (by simp [value] : value (values F) 0 = 0)]
    exact h.obstruction (label_values h hm) h.height (by decide) ha hb
  intro p hp
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp <;> rw [hp] <;> exact hh _ (by decide) (by decide)

/-- Preserve the row numbers in the earlier certificate by padding the three
omitted coefficients with empty equations. -/
def onlyGaps (db : Book) : List Check.Sum :=
  List.replicate 8 [] ++ [reads db 8,reads db 9,reads db 10]

variable [CharZero K]

theorem bridge {db : Book} {s t u : ℤ} (h : Zeroes (values F) (gaps m))
    (h₁ : Check.identity (gaps m) (reads db 8) s [[[(0,1,1)]]] = true)
    (h₂ : Check.identity (gaps m) (reads db 9) t [[[(1,1,1)]]] = true)
    (h₃ : Check.identity (gaps m) (reads db 10) u [[[(2,1,1)]]] = true) :
    Zeroes (values F) (onlyGaps db) := by
  have he := ((empty (values F)).cons (h.identity h₃)).cons (h.identity h₂)
  have hz (n : ℕ) : Zeroes (values F)
      (List.replicate n [] ++ [reads db 8,reads db 9,reads db 10]) := by
    induction n with
    | zero => exact he.cons (h.identity h₁)
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append]
      exact ih.cons rfl
  exact hz 8

end CornerData

end J2.Fourteen360
