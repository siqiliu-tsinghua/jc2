module

public import J2.Check.Filtered.Code

/-! # Projection and sparse readout for filtered polynomial certificates -/

@[expose] public section
noncomputable section
namespace J2.Check.Filtered
open Polynomial Packed

variable {R : Type*} [CommRing R] {e : Point R} {p n i j k d : ℕ}
    {s t : Table} {a b : Word} {m l : Key} {f g : R[X]}

theorem unpack_coeff (R : Type*) [CommRing R] (b : ℕ) (hi : i ≤ n) :
    (unpack R (n+1) b).coeff i = ↑(b / 64^i % 64) := by
  induction i generalizing n b with
  | zero =>
    rw [unpack,pow_zero,Nat.div_one]
    split
    · rename_i hb
      rw [Nat.mod_eq_of_lt hb,← C_eq_natCast,coeff_C_zero]
    rw [coeff_add,← C_eq_natCast,coeff_C_zero,coeff_X_mul_zero,add_zero]
  | succ i ih =>
    rw [unpack,pow_succ',← Nat.div_div_eq_div_mul]
    split
    · rename_i hb
      rw [← C_eq_natCast,coeff_C_succ,Nat.div_eq_of_lt hb]; simp
    cases n with
    | zero => omega
    | succ n =>
      rw [coeff_add,← C_eq_natCast,coeff_C_succ,zero_add,coeff_X_mul]
      exact ih _ (by omega)

namespace Form

def project (i : ℕ) (l : Code) : Form :=
  .data 0 (l.map fun t => (t.1,t.2/64^i%64))

def power (a : Form) : ℕ → Form
  | 0 => 1
  | n+1 => a*power a n

def int : ℤ → Form
  | .ofNat n => .num n
  | .negSucc n => -(.num (n+1) : Form)

def input (l : Check.Sum) : Form := match l with
  | [] => 0
  | (m,c)::s => int c * .param (0,m) + input s

variable (e : Point R)

@[simp] theorem run_num (n : ℕ) : run e (.num n) = ↑n := by rw [run]
@[simp] theorem run_ofNat (n : ℕ) : run e (OfNat.ofNat n) = ↑n := by rw [show
    (OfNat.ofNat n : Form) = .num n from rfl,run]
@[simp] theorem run_param (m : Key) : run e (.param m) = C (factor e m) := by rw [run]
@[simp] theorem run_mono (n : ℕ) : run e (.mono n) = X^n := by rw [run]
@[simp] theorem run_data (n : ℕ) (l : Code) : run e (.data n l) = row e n l := by rw [run]
@[simp] theorem run_radial (n : ℕ) (l : Code) :
    run e (.radial n l) = X*derivative (row e n l) := by rw [run]
@[simp] theorem run_add (a b : Form) : run e (a+b) = run e a+run e b := rfl
@[simp] theorem run_mul (a b : Form) : run e (a*b) = run e a*run e b := rfl
@[simp] theorem run_neg (a : Form) : run e (-a) = -run e a := rfl
@[simp] theorem run_sub (a b : Form) : run e (a-b) = run e a-run e b := by
  change run e (a+ -b) = _
  rw [run_add,run_neg,sub_eq_add_neg]
@[simp] theorem run_power (a : Form) (n : ℕ) : run e (a.power n) = run e a^n := by
  induction n with
  | zero => rw [power,run_ofNat,Nat.cast_one,pow_zero]
  | succ n ih => rw [power,run_mul,ih,pow_succ']
@[simp] theorem run_int (a : ℤ) : run e (int a) = ↑a := by
  cases a <;> simp [int]
@[simp] theorem run_input (l : Check.Sum) :
    run e (input l) = C (Check.eval e.vars l) := by
  induction l with
  | nil => rw [input,run_ofNat,Check.eval,map_zero,Nat.cast_zero]
  | cons t l ih =>
    obtain ⟨m,c⟩ := t
    simp [input,Check.eval,factor,ih]

theorem run_project (l : Code) (hi : i ≤ n) :
    run e (project i l) = C ((row e n l).coeff i) := by
  induction l with
  | nil => simp [project,row]
  | cons t l ih =>
    obtain ⟨m,b⟩ := t
    rw [project,run_data] at ih ⊢
    rw [List.map_cons,row,row,coeff_add,coeff_C_mul,unpack_coeff _ _ hi,map_add,map_mul,
      map_natCast,← ih]
    rw [unpack,ite_eq_left (Nat.mod_lt _ (by decide : 0 < 64))]

end Form

end J2.Check.Filtered
