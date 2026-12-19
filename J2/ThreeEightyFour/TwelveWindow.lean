module

public import J2.ThreeEightyFour.TwelveNormalize

/-! # Reading the descending coefficients of the balance equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial

variable {K : Type*} [Field K] {A L M B R T : K[X]} {a b c d u v w x y z : K}

namespace Window

section
variable {S : Type*} [Add S] [Mul S] [Sub S] [OfNat S 0] [OfNat S 2] [OfNat S 3] [OfNat S 7]

def shift (q : ℕ → S) (n i : ℕ) := if n ≤ i then q (i-n) else 0

def row (a b d : S) (q : ℕ → S) (i : ℕ) :=
  shift q 3 i+a*shift q 2 i+b*shift q 1 i+d*q i

def slope (a b : S) (q : ℕ → S) (i : ℕ) :=
  3*shift q 2 i+2*a*shift q 1 i+b*q i

def gate (N : ℕ → S) (a b d x y z : S) (q : ℕ → S) (i : ℕ) :=
  7*slope a b (row x y z q) i + row a b d (slope x y q) i -
    2*row a b d (row x y z (fun j => q (j+1)*N (j+1))) i

end

theorem coeff_shift (M : K[X]) (n i : ℕ) :
    (X^n*M).coeff i = shift M.coeff n i := coeff_X_pow_mul' _ _ _

theorem coeff_shift_one (M : K[X]) (i : ℕ) :
    (X*M).coeff i = shift M.coeff 1 i := by rw [← coeff_shift,pow_one]

theorem coeff_row (a b d : K) (M : K[X]) :
    (cubic a b d*M).coeff = row a b d M.coeff := by
  funext i
  simp only [row,cubic,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_shift,coeff_shift_one]

theorem coeff_slope (a b d : K) (M : K[X]) :
    (derivative (cubic a b d)*M).coeff = slope a b M.coeff := by
  have he : derivative (cubic a b d) = 3*X^2+2*C a*X+C b := by
    norm_num [cubic,derivative_mul,derivative_pow,map_ofNat]
    ring
  rw [he]
  funext i
  simp only [slope,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_shift,coeff_shift_one,
    coeff_ofNat_mul]

theorem at_coeff (g : Cubics (cubic a b d) (cubic x y z) M c) (i : ℕ) :
    gate Nat.cast a b d x y z M.coeff i = if i = 0 then c else 0 := by
  have he := congrArg (fun p => coeff p i) g.eqn
  have hd : (derivative M).coeff = fun j => M.coeff (j+1)*((j+1:ℕ):K) :=
    by funext j; simp [coeff_derivative]
  simpa only [balance,gate,mul_assoc,coeff_add,coeff_sub,coeff_ofNat_mul,coeff_row,coeff_slope,
    hd,coeff_C] using he

theorem drop (f q : ℕ → K) (i : ℕ) (h : ∀ j, i < j → f j = q j) :
    gate Nat.cast a b d x y z f (i+5)-gate Nat.cast a b d x y z q (i+5) =
    (24-2*(i:K))*(f i-q i) := by
  cases i with
  | zero =>
    norm_num [gate,row,slope,shift,h 1 (by decide),h 2 (by decide),h 3 (by decide),
      h 4 (by decide),h 5 (by decide),h 6 (by decide)]
    ring
  | succ i =>
    simp +arith only [gate,row,slope,shift]
    norm_num [h (i+2) (by omega),h (i+3) (by omega),h (i+4) (by omega),
      h (i+5) (by omega),h (i+6) (by omega),h (i+7) (by omega)]
    ring

theorem unique [CharP K 31] (g : Cubics (cubic a b d) (cubic x y z) M c)
    (q : ℕ → K) (hl : q 12 = 1) (hu : ∀ i, 12 < i → q i = 0)
    (he : ∀ i, i < 12 → gate Nat.cast a b d x y z q (i+5) = 0) :
    M.coeff = q := by
  suffices ∀ n i : ℕ, 12-i < n → M.coeff i = q i from funext (fun i => this 13 i (by omega))
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    rcases lt_trichotomy i 12 with h|h|h
    · have ht := drop (a := a) (b := b) (d := d) (x := x) (y := y) (z := z)
        M.coeff q i (fun j hj => ih j (by omega))
      rw [at_coeff g,he i h,ite_eq_right_iff.mpr (by simp),sub_self] at ht
      have hn : (24:K)-2*(i:K) ≠ 0 := by
        have hz : (↑(24-2*i:ℕ) : K) ≠ 0 := by
          rw [Ne,CharP.cast_eq_zero_iff K 31]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        rw [Nat.cast_sub (by omega),Nat.cast_mul] at hz
        norm_num at hz
        exact hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hn)
    · rw [h,hl,← g.dm,g.mm.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (g.dm.trans_lt h),hu i h]

end Window

end J2.ThreeEightyFour.Twelve
