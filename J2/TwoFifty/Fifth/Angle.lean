module

public import J2.Fold.Head
public import J2.Check.Target
public import J2.Check.Horner
public import J2.Check.Monic

/-! # Cubic angle and a place over 103 for every normalized solution -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold Check Good IsLocalRing

variable {K : Type*} [Field K] {F G : Series K} {m : ℕ}

structure Angle (F G : Series K) : Prop extends Head (k := 10) 4 10 F G where
  width : ∀ i, 3 < i → F i 0 = 0
  height : ∀ i, 8 < i → G i 0 = 0
  top : F 3 0 ≠ 0

namespace Angle

def labels (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m
  | 2 => 2
  | 3 => 3
  | _ => 0

def values (F : Series K) (i : ℕ) := F i 0

def gap (m k : ℕ) :=
  Check.remove 0 (Corner.step 4 10 (labels m) k (Corner.numerators 4 10 (labels m) 8))

def gaps (m : ℕ) := [gap m 8,gap m 9]

theorem label_values (h : Angle F G) (hm : F 1 0 = value (values F) m) :
    ∀ i, value (values F) (labels m i) = F i 0 := by
  intro i
  rcases le_or_gt i 3 with hi|hi
  · interval_cases i
    · exact (value_one _).trans h.left.symm
    · exact hm.symm
    · exact value_prime _ (by decide : Nat.Prime 2)
    · exact value_prime _ (by decide : Nat.Prime 3)
  have he : labels m i = 0 := by unfold labels; split <;> omega
  simp [he,h.width i hi,value]

theorem gaps_zero (h : Angle F G) (hm : F 1 0 = value (values F) m) :
    Zeroes (values F) (gaps m) := by
  have hh (a : ℕ) (ha : a+1 ≤ 10) (hb : 8 ≤ a) : Check.eval (values F) (gap m a) = 0 := by
    rw [gap,eval_remove (by simp [value] : value (values F) 0 = 0)]
    exact h.obstruction (label_values h hm) h.height (by decide) ha hb
  intro p hp
  simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with hp|hp <;> rw [hp] <;> exact hh _ (by decide) (by decide)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem degenerate : Check.identity (gaps 0) [(3^5,1)] 1605264998400
    [[[(0,9,54),(0,8,-3),(1,6,-1)]]] = true := by decide +kernel

/-- The monic relation for 2916 times the quadratic coefficient. -/
def cubic : List ℤ := [-2166862104,5042493,-3902]

theorem principal : Check.identity (gaps 1) (times (3^4,1) (Horner.monic 2 2916 cubic)) 11744051200
    [[[(0,3,-29253312),(0,9,997691904),(0,2,-98729928),(0,6,3455809920),(0,18,2176782336),
       (0,4,-545665248),(0,12,-11313893376),(0,8,2688225408),(0,24,-1088391168),
       (0,16,-1078313472),(1,1,5027913),(1,3,-189761616),(1,9,-166281984),(1,2,24538140),
       (1,6,694521216),(1,18,-362797056),(1,4,-156309264),(1,12,-223388928),
       (1,8,134789184)]]] = true := by decide +kernel

theorem relation : Check.identity (gaps 1) (times (3^4,1) (Horner.linear 2 3 [208] [-77,336,-432]))
    951268147200 [[[(0,3,-64),(0,9,3584),(0,2,-216),(0,6,11904),(0,4,-2496),(0,12,1536),
      (0,8,1152),(1,1,11),(1,3,-656),(1,9,512),(1,2,120),(1,6,192),(1,4,-144)]]] = true :=
  by decide +kernel

open Packed Polynomial in
theorem irreducible : Irreducible (monicVal (X : ℤ[X]) cubic) := by
  obtain ⟨hm,hd⟩ := monic_degree cubic
  apply irreducible_of_no_fixed (by decide : Nat.Prime 7) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 7 cubic) 0 := hx ▸ monic_ok (by decide : 0 < 7) x cubic
  rw [hd] at hle
  change n ≤ 1 at hle
  obtain rfl : n = 1 := by omega
  exact not_fixed (by decide) hf (by decide +kernel :
    testFixed 7 1 (monicWord 7 cubic) 66309 65538 1538 [(198145,327682),(256,6)] = true)

variable [CharZero K]

theorem nonzero (h : Angle F G) : F 1 0 ≠ 0 := by
  intro hn
  have hz := (h.gaps_zero (m := 0) (by simp [value,hn])).identity degenerate
  rw [Check.eval,value_pow,value_prime _ (by decide : Nat.Prime 3),Int.cast_one,one_mul,
    Check.eval,add_zero] at hz
  exact pow_ne_zero 5 h.top hz

theorem reduce (h : Angle F G) (hf : F 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 103 ∧ Red A (F 2 0) 86 ∧
      Red A (F 3 0) 68 := by
  have hz := h.gaps_zero (hf.trans (value_one _).symm)
  have h₁ := hz.identity principal
  have h₂ := hz.identity relation
  rw [eval_times,value_pow,value_prime _ (by decide : Nat.Prime 3),Int.cast_one,one_mul,
    Horner.monic_eval,value_prime _ (by decide : Nat.Prime 2)] at h₁
  rw [eval_times,value_pow,value_prime _ (by decide : Nat.Prime 3),Int.cast_one,one_mul,
    Horner.linear_eval,value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 3)] at h₂
  have hn : values F 3 ^ 4 ≠ 0 := pow_ne_zero 4 h.top
  obtain ⟨A,hA,hb⟩ := Packed.at_prime (r := 86) (c := 2916) (by decide : Nat.Prime 103)
    (by decide) irreducible ((mul_eq_zero.mp h₁).resolve_left hn) (by decide +kernel)
  have hc := Horner.solve (s := 68) (by decide : Nat.Prime 103) hb
    ((mul_eq_zero.mp h₂).resolve_left hn) (by decide +kernel) (by decide +kernel)
  exact ⟨A,hA,by simpa [values] using hb,by simpa [values] using hc⟩

end Angle

end J2.TwoFifty.Fifth
