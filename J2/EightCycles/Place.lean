module

public import J2.EightCycles.Label
public import J2.Check.Monic
public import J2.Good.Primitive
public import J2.Poles.Rescale

/-! # A place at which the octic becomes explicit in characteristic 97 -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD Good Poles IsLocalRing

open Check.Packed
variable {K : Type*} [Field K] [CharZero K] {u x : K} {A : ValuationSubring K}
    {L : Polynomial K}

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) [3,0]) := by
  obtain ⟨hm,hd⟩ := monic_degree [3,0]
  apply irreducible_of_no_fixed (by decide : Nat.Prime 5) hm (by rw [hd]; decide)
  intro E _ _ t ht n hn hle
  rw [hd] at hle
  have en : n = 1 := by change n ≤ 1 at hle; omega
  rw [monic_eval] at ht
  norm_num [monicVal] at ht
  rw [en,pow_one]
  intro he
  have hx : (8:E)*t = 0 := by
    linear_combination he - (t^3-3*t)*ht
  have hh : (8:E) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5]; decide
  have hz := (mul_eq_zero.mp hx).resolve_left hh
  have hc : (3:E) ≠ 0 := by rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 5]; decide
  simp [hz,hc] at ht

theorem place (hu : u^2+3 = 0) : ∃ A : ValuationSubring K,
    CharP (ResidueField A) 97 ∧ Red A u 26 := by
  have hh : aeval u (monicVal (X : ℤ[X]) [3,0]) = 0 := by
    rw [monic_eval]
    norm_num [monicVal]
    linear_combination hu
  have he : aeval (↑(26:ℕ) : ZMod 97) (monicVal (X : ℤ[X]) [3,0]) = 0 := by
    rw [monic_eval]
    decide +kernel
  exact over_root (by decide : Nat.Prime 97) (monic_degree _).1 irreducible hh he

def model (E : Type*) [Field E] : E[X] :=
  X^8+C 89*X^7+C 10*X^6+C 2*X^5+C 27*X^4+C 42*X^3+C 17*X^2+C 63*X+C 62

omit [CharZero K] in
theorem value_red [CharP (ResidueField A) 97] (hu : Red A u 26) (i k : ℕ)
    (hn : ¬ 97 ∣ (line i).2.2)
    (he : (97:ℤ) ∣ ((line i).2.2:ℤ)*k-((line i).1*26+(line i).2.1)) :
    Red A (value u i) k := by
  have hd : ((line i).2.2:ResidueField A) ≠ 0 := by
    rwa [Ne,CharP.cast_eq_zero_iff _ 97]
  apply (((Red.nat A (line i).1).mul hu).add (Red.int A (line i).2.1)).solve
    (Red.nat _ _) hd (mul_div_cancel₀ _ ((Red.nat _ _).ne hd))
  have hx := (CharP.intCast_eq_zero_iff (ResidueField A) 97 _).mpr he
  push_cast at hx
  exact sub_eq_zero.mp hx

omit [CharZero K] in
theorem normalized [CharP (ResidueField A) 97] (hu : Red A u 26) (hx : x ≠ 0)
    (hd : L.natDegree = 8) (hf : ∀ i ≤ 8, L.reverse.coeff i = x^i*value u i) :
    RedPoly A (scaled x 8 L) (model (ResidueField A)) := by
  apply RedPoly.of_coeff
  intro j
  by_cases hj : j ≤ 8
  · have he := hf (8-j) (by omega)
    rw [coeff_reverse,hd,revAt_le (by omega),Nat.sub_sub_self hj] at he
    rw [scaled,coeff_C_mul,Good.coeff_dilate,he,mul_right_comm (x^(8-j)),← pow_add,
      Nat.sub_add_cancel hj,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hx),one_mul]
    interval_cases j <;>
      norm_num [model,coeff_C_mul_X_pow,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    · exact value_red hu 8 62 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 7 63 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 6 17 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 5 42 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 4 27 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 3 2 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 2 10 (by decide +kernel) (by decide +kernel)
    · exact value_red hu 1 89 (by decide +kernel) (by decide +kernel)
    · simpa using value_red hu 0 1 (by decide +kernel) (by decide +kernel)
  have hm : (model (ResidueField A)).natDegree ≤ 8 := by
    unfold model
    compute_degree!
  rw [coeff_eq_zero_of_natDegree_lt (hm.trans_lt (by omega : 8 < j)),
    coeff_eq_zero_of_natDegree_lt (show (scaled x 8 L).natDegree < j by
      rw [scaled_degree hx hd]; omega)]
  exact Red.zero _

end J2.EightCycles
