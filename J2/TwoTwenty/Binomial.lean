module

public import J2.TwoTwenty.Frobenius

/-! # The twenty-fifth coefficient in the first variation of the pure corner -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {R : Type*} [CommRing R]

local notation "D" => (1+X:Polynomial R)

def binomial (R : Type*) [CommRing R] : Polynomial R :=
  ∑ i ∈ Finset.range 31, C ((Nat.choose 31 i / 31 : ℕ) : R) * X^i

theorem choose_dvd {i : ℕ} (hn : i ≠ 0) (hi : i < 31) : 31 ∣ Nat.choose 31 i := by
  have ht := congrArg (fun q : Polynomial (ZMod 31) => q.coeff i)
    (add_pow_expChar (1 : Polynomial (ZMod 31)) X 31)
  simp only [coeff_one_add_X_pow,one_pow,coeff_add,coeff_one,ite_eq_right hn,coeff_X_pow,
    ite_eq_right hi.ne,zero_add] at ht
  exact (CharP.cast_eq_zero_iff (ZMod 31) 31 _).mp ht

theorem binomial_agree : GD.Agree 31 (D^31-1) (31*binomial R) := by
  refine GD.Agree.of_coeff fun i hi => ?_
  rw [coeff_sub,coeff_one_add_X_pow,coeff_one,coeff_ofNat_mul,binomial,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,ite_eq_left hi]
  by_cases he : i = 0
  · subst i; norm_num
  rw [ite_eq_right he,sub_zero,← Nat.cast_ofNat (R := R) (n := 31),← Nat.cast_mul,
    Nat.mul_div_cancel' (choose_dvd he hi)]

theorem binomial_25 [IsDomain R] [CharZero R] :
    (D^13*binomial R).coeff 25 = 45446176776 := by
  have he := ((GD.Agree.refl (D^13)).mul binomial_agree).coeff (by decide : 25 < 31)
  have hc : Nat.choose 44 25 = 1408831480056 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  rw [mul_sub,← pow_add,mul_one,coeff_sub,show 13+31 = 44 by rfl,coeff_one_add_X_pow,
    coeff_one_add_X_pow,hc,Nat.choose_eq_zero_of_lt (by decide : 13 < 25),
    mul_left_comm _ 31,coeff_ofNat_mul] at he
  apply mul_left_cancel₀ (by norm_num : (31:R) ≠ 0)
  push_cast at he
  linear_combination -he

theorem binomial_25_map [IsDomain R] [CharZero R] {E : Type*} [Field E] [CharP E 31]
    (φ : R →+* E) : ((1+X)^13*(binomial R).map φ).coeff 25 = 14 := by
  have he := congrArg φ (binomial_25 (R := R))
  rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,map_X,
    Polynomial.map_one,map_ofNat φ] at he
  rw [he]
  have hp : (31:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 31
  linear_combination 1466005702*hp

end J2.TwoTwenty
