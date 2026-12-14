module

public import J2.Check.PackedFrobenius
public import J2.Good.Frobenius

/-! # Specializing a packed monic polynomial at a chosen residue root -/

@[expose] public section
noncomputable section
namespace J2.Check.Packed
open Good IsLocalRing Polynomial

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

theorem at_prime {K : Type*} [Field K] [CharZero K] {b : K} {c p r : ℕ} {l : List ℤ}
    (hp : Nat.Prime p) (hn : ¬ p ∣ c) (hir : Irreducible (monicVal (X : ℤ[X]) l))
    (h : monicVal ((c:K)*b) l = 0) (hr : monicVal (↑(c*r) : ZMod p) l = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) p ∧ Red A b r := by
  rw [← monic_eval] at h hr
  obtain ⟨A,hA,H⟩ := over_root hp (monic_degree _).1 hir h hr
  have hu : (↑c : ResidueField A) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff _ p]
  exact ⟨A,hA,H.solve (Red.nat A c) hu rfl (Nat.cast_mul _ _).symm⟩

end J2.Check.Packed
