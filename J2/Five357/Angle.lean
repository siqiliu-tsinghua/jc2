module

public import J2.Fold.Head
public import J2.Check.Target
public import J2.Check.Horner
public import J2.Check.Monic

/-! # The missing sixth term and the cubic choice of a place over 41 -/

@[expose] public section
noncomputable section
namespace J2.Five357
open Fold Check Good IsLocalRing

variable {K : Type*} [Field K] {F G : Series K} {m : ℕ}

structure Angle (F G : Series K) : Prop extends Head (k := 6) 7 17 F G where
  width : ∀ i, 2 < i → F i 0 = 0
  height : ∀ i, 5 < i → G i 0 = 0
  top : F 2 0 ≠ 0

namespace Angle

def labels (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => m
  | 2 => 2
  | _ => 0

def values (F : Series K) (i : ℕ) := F i 0

def gap (m : ℕ) :=
  Check.remove 0 (Corner.step 7 17 (labels m) 5 (Corner.numerators 7 17 (labels m) 5))

theorem label_values (h : Angle F G) (hm : F 1 0 = value (values F) m) :
    ∀ i, value (values F) (labels m i) = F i 0 := by
  intro i
  rcases le_or_gt i 2 with hi|hi
  · interval_cases i
    · exact (value_one _).trans h.left.symm
    · exact hm.symm
    · exact value_prime _ (by decide : Nat.Prime 2)
  have he : labels m i = 0 := by unfold labels; split <;> omega
  simp [he,h.width i hi,value]

theorem gap_zero (h : Angle F G) (hm : F 1 0 = value (values F) m) :
    Zeroes (values F) [gap m] := by
  intro p hp
  rw [List.mem_singleton.mp hp,gap,eval_remove (by simp [value] : value (values F) 0 = 0)]
  exact h.obstruction (label_values h hm) h.height (by decide) (by decide) (by decide)

theorem degenerate : Check.identity [gap 0] [(2^3,1)] 20991600
    [[[(0,1,1)]]] = true := by decide +kernel

/-- The monic relation for 35 times the quadratic coefficient. -/
def cubic : List ℤ := [-825,275,-30]

theorem principal : Check.identity [gap 1] (Horner.monic 2 35 cubic) 2448
    [[[(0,1,5)]]] = true := by decide +kernel

open Packed Polynomial in
theorem irreducible : Irreducible (monicVal (X : ℤ[X]) cubic) := by
  obtain ⟨hm,hd⟩ := monic_degree cubic
  apply irreducible_of_no_fixed (by decide : Nat.Prime 2) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x (monicWord 2 cubic) 0 := hx ▸ monic_ok (by decide : 0 < 2) x cubic
  rw [hd] at hle
  change n ≤ 1 at hle
  obtain rfl : n = 1 := by omega
  exact not_fixed (by decide) hf (by decide +kernel :
    testFixed 2 1 (monicWord 2 cubic) 65536 257 1 [(256,0)] = true)

variable [CharZero K]

theorem nonzero (h : Angle F G) : F 1 0 ≠ 0 := by
  intro hn
  have hz := (h.gap_zero (m := 0) (by simp [value,hn])).identity degenerate
  rw [Check.eval,value_pow,value_prime _ (by decide : Nat.Prime 2),Int.cast_one,one_mul,
    Check.eval,add_zero] at hz
  exact pow_ne_zero 3 h.top hz

theorem reduce (h : Angle F G) (hf : F 1 0 = 1) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 41 ∧ Red A (F 2 0) 32 := by
  have hz := (h.gap_zero (hf.trans (value_one _).symm)).identity principal
  rw [Horner.monic_eval,value_prime _ (by decide : Nat.Prime 2)] at hz
  obtain ⟨A,hA,hb⟩ := Packed.at_prime (r := 32) (c := 35) (by decide : Nat.Prime 41)
    (by decide) irreducible hz (by decide +kernel)
  exact ⟨A,hA,by simpa [values] using hb⟩

end Angle

end J2.Five357
