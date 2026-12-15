module

public import J2.Check.Filtered.Table

/-! # Certificates for polynomial differential identities over a nilpotent thickening -/

@[expose] public section
noncomputable section
namespace J2.Check.Filtered
open Polynomial Packed

abbrev Code := List (Key × ℕ)

def load (radial : Bool) (n : ℕ) (c : Code) : Table :=
  c.map fun t => (t.1,read radial (n+1) t.2 0)

noncomputable def row {R : Type*} [CommRing R] (e : Point R) (n : ℕ) : Code → R[X]
  | [] => 0
  | (m,b)::c => C (factor e m)*unpack R (n+1) b+row e n c

variable {R : Type*} [CommRing R] {e : Point R} {p n i j k d : ℕ}
    {s t : Table} {a b : Word} {m l : Key} {f g : R[X]}

theorem bound (e : Point R) (n : ℕ) (c : Code) : (row e n c).natDegree ≤ n := by
  induction c with
  | nil => simp [row]
  | cons t l ih =>
    obtain ⟨m,b⟩ := t
    rw [row]
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans (unpack_degree R n b)) ih

theorem load_ok (e : Point R) (n : ℕ) (c : Code) : Holds e (load false n c) (row e n c) := by
  induction c with
  | nil => exact .nil
  | cons t l ih =>
    obtain ⟨m,b⟩ := t
    exact .cons (read_ok R _ _ _) ih

theorem radial_ok (e : Point R) (n : ℕ) (c : Code) :
    Holds e (load true n c) (X*derivative (row e n c)) := by
  induction c with
  | nil => rw [row,map_zero,mul_zero]; exact .nil
  | cons t l ih =>
    obtain ⟨m,b⟩ := t
    rw [row,map_add,derivative_C_mul,mul_add,mul_left_comm X (C _)]
    have h := read_radial R (n+1) b 0
    rw [op,Nat.cast_zero,zero_mul,zero_add] at h
    exact .cons h ih

def shift (n : ℕ) : Word := (base^n,1)

theorem shift_ok (R : Type*) [CommRing R] (n : ℕ) : Represents (shift n) ((X:R[X])^n) :=
  ⟨X^n,by simp [shift],by simp [shift],by simp⟩

inductive Form
  | num : ℕ → Form
  | param : Key → Form
  | mono : ℕ → Form
  | data : ℕ → Code → Form
  | radial : ℕ → Code → Form
  | add : Form → Form → Form
  | mul : Form → Form → Form
  | neg : Form → Form

instance : Add Form := ⟨Form.add⟩
instance : Mul Form := ⟨Form.mul⟩
instance : Neg Form := ⟨Form.neg⟩
instance : Sub Form := ⟨fun f g => f+ -g⟩
instance (n : ℕ) : OfNat Form n := ⟨Form.num n⟩

namespace Form

def compile (p d : ℕ) : Form → Table
  | .num n => [((0,1),lit n)]
  | .param m => [(m,lit 1)]
  | .mono n => [((0,1),shift n)]
  | .data n l => load false n l
  | .radial n l => load true n l
  | .add a b => merge (compile p d a) (compile p d b)
  | .mul a b => times d (compile p d a) (compile p d b)
  | .neg a => scale d (0,1) (lit (p-1)) (compile p d a)

def check (p d n : ℕ) (a : Form) := checkTable p n (compile p d a)

noncomputable def run (e : Point R) : Form → R[X]
  | .num n => n
  | .param m => C (factor e m)
  | .mono n => X^n
  | .data n l => row e n l
  | .radial n l => X*derivative (row e n l)
  | .add a b => run e a + run e b
  | .mul a b => run e a * run e b
  | .neg a => -run e a

variable [CharP R p]

theorem sound (hp : 0 < p) (hz : e.z^d = 0) (a : Form) :
    Holds e (compile p d a) (run e a) := by
  induction a with
  | num n => exact .atom (literal R n)
  | param m =>
    simpa only [compile,run,Nat.cast_one,mul_one,add_zero] using
      Holds.cons (e := e) (m := m) (literal R 1) .nil
  | mono n => exact .atom (shift_ok R _)
  | data n l => exact load_ok _ _ _
  | radial n l => exact radial_ok _ _ _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul hz jh
  | neg a ih =>
    have h := ih.scaled hz (literal R (p-1)) (0,1)
    rw [Nat.cast_sub hp,CharP.cast_eq_zero (R[X]) p,Nat.cast_one,
      show factor e (0,1) = 1 by simp [factor,value_one],map_one,one_mul,zero_sub,neg_one_mul] at h
    exact h

theorem eq_zero (hp : 0 < p) (hq : p ≤ 64) (hz : e.z^d = 0)
    {a : Form} (hc : check p d 0 a = true) : run e a = 0 := by
  ext i
  rw [(sound hp hz a).vanish hq hc i (.inl rfl),coeff_zero]

theorem low (hp : 0 < p) (hq : p ≤ 64) (hz : e.z^d = 0)
    {a : Form} (hc : check p d n a = true) : X^n ∣ run e a :=
  X_pow_dvd_iff.mpr fun i hi => (sound hp hz a).vanish hq hc i (.inr hi)

end Form

end J2.Check.Filtered
