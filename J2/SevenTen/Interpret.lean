module

public import J2.SevenTen.Read
public import J2.SevenTen.Recurrences

/-! # Identifying the checked polynomials with the two variations -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Certificate
open Check Check.Lanes Polynomial

variable {K : Type*} [Field K] [CharP K 73] {f k : K[X]} (h : Root f k)
include h

theorem Root.readU : Reads (env f) 16 36 U (Formal.first k) := by
  apply read_test first_test
  intro i hi
  exact h.readE.mix h.readK _ _ _ (by decide) (by decide) hi hi

theorem Root.readD : Reads (env f) 32 36 D (Formal.part f k) := by
  apply read_test part_test
  intro i hi
  rw [Formal.part,Formal.coeff_high,discarded]
  split
  · rw [Bundle.eval_ofNat,Nat.cast_zero]
  · exact h.readF2.mul h.readU (by decide) (by decide) hi hi

theorem Root.readV : Reads (env f) 32 36 V (Formal.second f k) := by
  apply read_test second_test
  intro i hi
  rw [Formal.second,coeff_add,quadratic,Bundle.eval_add]
  exact congrArg₂ (· + ·)
    (h.readE.mix h.readU _ _ _ (by decide) (by decide) (by omega) (by omega))
    (h.readD.mix h.readK _ _ _ (by decide) (by decide) hi (by omega))

theorem Root.readL : Bundle.eval (env f) (.row L) = Formal.obstruction f k := by
  have ht := Bundle.verified (env f) (by decide : 0 < 73) (by decide) condition_test
  rw [Bundle.eval_sub,sub_eq_zero] at ht
  rw [ht,condition,Formal.obstruction]
  simp only [Bundle.eval_sub,Bundle.eval_mul,Bundle.eval_add]
  rw [Bundle.eval_ofNat (env f) 11,Bundle.eval_ofNat (env f) 2,h.readK.get (by decide) (by decide),h.readU.get (by decide) (by decide),
    h.readK2.get (by decide) (by decide),h.readV.get (by decide) (by decide),
    h.readK.mul h.readV (by decide) (by decide) (by decide) (by decide),
    h.readU.mul h.readU (by decide) (by decide) (by decide) (by decide),
    h.readK.mul h.readU (by decide) (by decide) (by decide) (by decide),pow_two (Formal.first k)]
  norm_num

end J2.SevenTen.Certificate
