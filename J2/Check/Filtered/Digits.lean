module

public import J2.Check.Filtered.Word

/-! # Full and truncated modular checks on carry-free polynomial rows -/

@[expose] public section
noncomputable section
namespace J2.Check.Filtered
open Polynomial Packed

variable {R : Type*} [CommRing R] {p n i j k b : ℕ} {f g : R[X]}

def lowPart (n x : ℕ) := if n = 0 then x else x % base^n

def test (p n : ℕ) (w : Word) : Bool :=
  w.2 < base && Lanes.fast p 128 (lowPart n w.1)

def Vanishes (n : ℕ) (f : R[X]) := ∀ i, n = 0 ∨ i < n → f.coeff i = 0

theorem digit (f : ℕ[X]) (h : f.eval 1 < base) (i : ℕ) :
    f.eval base / base^i % base = f.coeff i := by
  induction i generalizing f with
  | zero =>
    obtain ⟨a,g,rfl⟩ := Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at h
    rw [pow_zero,Nat.div_one,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show a < base by omega),coeff_add,
      coeff_C_zero,coeff_X_mul_zero,add_zero]
  | succ i ih =>
    obtain ⟨a,g,rfl⟩ := Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at h
    rw [pow_succ',← Nat.div_div_eq_div_mul,Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (show a < base by omega),zero_add,
      coeff_add,coeff_C_succ,zero_add,coeff_X_mul,ih g (by omega)]

theorem all_digits {x : ℕ} (h : divisible p k x = true) (i : ℕ) :
    p ∣ x / base^i % base := by
  induction k generalizing x i with
  | zero =>
    simp only [divisible,beq_iff_eq] at h
    simp [h]
  | succ k ih =>
    simp only [divisible,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with rfl|⟨h,hs⟩
    · simp
    cases i with
    | zero => simpa using Nat.dvd_of_mod_eq_zero h
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul]
      exact ih hs i

theorem low_digit {x : ℕ} (hi : n = 0 ∨ i < n) :
    lowPart n x / base^i % base = x / base^i % base := by
  rw [lowPart]; split
  · rfl
  rename_i hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (hi.resolve_left hn : i+1 ≤ n)
  rw [hj,pow_add,pow_succ,mul_assoc,
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

theorem Represents.zero [CharP R p] {w : Word} (h : Represents w f) (hp : p ≤ 64)
    (he : test p n w = true) : Vanishes n f := by
  obtain ⟨t,ht,hb,rfl⟩ := h
  rw [test,Bool.and_eq_true,decide_eq_true_eq,← hb,← ht] at he
  intro i hi
  have hh := all_digits (Lanes.fast_ok hp he.2) i
  rw [low_digit hi,digit t he.1] at hh
  rw [coeff_map,Nat.coe_castRingHom]
  exact (CharP.cast_eq_zero_iff R p _).mpr hh

end J2.Check.Filtered
