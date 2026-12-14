module

public import J2.TwoTwentyFive.First.Frobenius
public import J2.Good.Frobenius

/-! # A place above 43 at the specified quadratic coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Check.Packed Good IsLocalRing Polynomial

theorem monic_degree (l : List ℤ) :
    (monicVal (X : ℤ[X]) l).Monic ∧ (monicVal (X : ℤ[X]) l).natDegree = l.length := by
  induction l with
  | nil => simp [monicVal]
  | cons a l ih =>
    rw [monicVal,← C_eq_intCast,natDegree_C_add,natDegree_X_mul ih.1.ne_zero,ih.2]
    refine ⟨(monic_X.mul ih.1).add_of_right (degree_lt_degree ?_),rfl⟩
    rw [natDegree_C,natDegree_X_mul ih.1.ne_zero]
    omega

theorem monic_eval {K : Type*} [CommRing K] (x : K) (l : List ℤ) :
    aeval x (monicVal (X : ℤ[X]) l) = monicVal x l := by
  induction l with
  | nil => rw [monicVal,map_one,monicVal]
  | cons a l ih => rw [monicVal,map_add,map_intCast,map_mul,aeval_X,ih,monicVal]

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) coefficients) := by
  obtain ⟨hm,hd⟩ := monic_degree coefficients
  apply irreducible_of_no_fixed (by decide : Nat.Prime 113) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x relation 0 := hx ▸ monic_ok (by decide : 0 < 113) x coefficients
  rw [hd] at hle
  change n ≤ 15 at hle
  interval_cases n
  · exact not_fixed (by decide) hf fixed1
  · exact not_fixed (by decide) hf fixed2
  · exact not_fixed (by decide) hf fixed3
  · exact not_fixed (by decide) hf fixed4
  · exact not_fixed (by decide) hf fixed5
  · exact not_fixed (by decide) hf fixed6
  · exact not_fixed (by decide) hf fixed7
  · exact not_fixed (by decide) hf fixed8
  · exact not_fixed (by decide) hf fixed9
  · exact not_fixed (by decide) hf fixed10
  · exact not_fixed (by decide) hf fixed11
  · exact not_fixed (by decide) hf fixed12
  · exact not_fixed (by decide) hf fixed13
  · exact not_fixed (by decide) hf fixed14
  · exact not_fixed (by decide) hf fixed15

theorem place {K : Type*} [Field K] [CharZero K] {b : K}
    (h : monicVal (202885350*b) coefficients = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 43 ∧ Red A b 5 := by
  rw [← monic_eval] at h
  have hp : aeval (↑(202885350*5:ℕ) : ZMod 43) (monicVal (X : ℤ[X]) coefficients) = 0 := by
    rw [monic_eval]
    decide +kernel
  obtain ⟨A,hA,H⟩ := over_root (by decide : Nat.Prime 43) (monic_degree _).1 irreducible h hp
  have hn : (↑(202885350:ℕ) : ResidueField A) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ 43]; decide
  exact ⟨A,hA,H.solve (Red.nat A 202885350) hn (by norm_num) (by norm_num)⟩

end J2.TwoTwentyFive.Full
