module

public import J2.Fold.Head
public import J2.TwoTwentyFive.First.Elimination
public import J2.Check.Target

/-! # Every actual quartic angle has the chosen reduction at 43 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Fold Check Good IsLocalRing

variable {K : Type*} [Field K] {F G : Series K} {m : ℕ}

structure Angle (F G : Series K) : Prop extends Head (k := 10) 5 9 F G where
  width : ∀ i, 4 < i → F i 0 = 0
  height : ∀ i, 7 < i → G i 0 = 0
  top : F 4 0 ≠ 0

def labels (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m
  | 2 => 7
  | 3 => 3
  | 4 => 2
  | _ => 0

def values (F : Series K) : ℕ → K
  | 7 => F 2 0
  | 3 => F 3 0
  | _ => F 4 0

def gap (m k : ℕ) :=
  Check.remove 0 (Corner.step 5 9 (labels m) k (Corner.numerators 5 9 (labels m) 7))

def gaps (m : ℕ) := [gap m 7,gap m 8,gap m 9]

theorem label_values (h : Angle F G) (hm : F 1 0 = value (values F) m) :
    ∀ i, value (values F) (labels m i) = F i 0 := by
  intro i
  rcases le_or_gt i 4 with hi|hi
  · interval_cases i
    · exact (value_one _).trans h.left.symm
    · exact hm.symm
    · exact value_prime _ (by decide : Nat.Prime 7)
    · exact value_prime _ (by decide : Nat.Prime 3)
    · exact value_prime _ (by decide : Nat.Prime 2)
  have he : labels m i = 0 := by unfold labels; split <;> omega
  simp [he,h.width i hi,value]

theorem Angle.gaps_zero (h : Angle F G) (hm : F 1 0 = value (values F) m) :
    Zeroes (values F) (gaps m) := by
  have hh (a : ℕ) (ha : a+1 ≤ 10) (hb : 7 ≤ a) : Check.eval (values F) (gap m a) = 0 := by
    rw [gap,eval_remove (by simp [value] : value (values F) 0 = 0)]
    exact h.obstruction (label_values h hm) h.height (by decide) ha hb
  intro p hp
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp|hp <;> rw [hp] <;> exact hh _ (by decide) (by decide)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem degenerate : Check.identity (gaps 0) [(2^5,1)] 16973496540000000000
    [[[(0,8,1496781000),(0,81,26204400),(0,126,11893500),(0,196,-46054800),
       (1,12,-25178700),(1,189,-1746960),(1,294,1357710),
       (2,18,226090),(2,28,639650),(2,441,80069),(2,686,-51172)]]] = true := by decide +kernel

theorem eighth : Check.identity (gaps 1) e8 72576 [[[(0,1,1)]]] = true := by decide +kernel
theorem ninth : Check.identity (gaps 1) e9 362880 [[[(1,1,1)]]] = true := by decide +kernel
theorem tenth : Check.identity (gaps 1) e10 32659200 [[[(2,1,1)]]] = true := by decide +kernel

variable [CharZero K]

theorem Angle.nonzero (h : Angle F G) : F 1 0 ≠ 0 := by
  intro hn
  have hz := (h.gaps_zero (m := 0) (by simp [value,hn])).identity degenerate
  rw [Check.eval,value_pow,value_prime _ (by decide : Nat.Prime 2),Int.cast_one,one_mul,
    Check.eval,add_zero] at hz
  exact pow_ne_zero 5 h.top hz

theorem Angle.relations (h : Angle F G) (hf : F 1 0 = 1) : Zeroes (values F) equations := by
  have ht := h.gaps_zero (hf.trans (value_one _).symm)
  intro p hp
  simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ht.identity eighth
  · exact ht.identity ninth
  · exact ht.identity tenth

theorem Angle.reduce (h : Angle F G) (hf : F 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 43 ∧ Red A (F 2 0) 5 ∧
      Red A (F 3 0) 7 ∧ Red A (F 4 0) 4 := by
  have hz := h.relations hf
  have h₁ := hz.identity principal
  have h₂ := hz.identity cubicRelation
  have h₃ := hz.identity quarticRelation
  rw [Horner.monic_eval,value_prime _ (by decide : Nat.Prime 7)] at h₁
  rw [Horner.linear_eval,value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 3)] at h₂
  rw [Horner.linear_eval,value_prime _ (by decide : Nat.Prime 7),
    value_prime _ (by decide : Nat.Prime 2)] at h₃
  norm_num only [Nat.cast_ofNat] at h₁
  obtain ⟨A,hA,hb⟩ := place h₁
  have ht : Red A (F 2 0) (↑(5:ℕ)) := by simpa [values] using hb
  have hc := Horner.solve (s := 7) (by decide : Nat.Prime 43) ht h₂
    (by decide +kernel) (by decide +kernel)
  have hd := Horner.solve (s := 4) (by decide : Nat.Prime 43) ht h₃
    (by decide +kernel) (by decide +kernel)
  exact ⟨A,hA,hb,by simpa [values] using hc,by simpa [values] using hd⟩

end J2.TwoTwentyFive.Full
