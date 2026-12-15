module

public import J2.Check.Lanes.Sparse
public import J2.Check.PackedRow
public import J2.Check.Facts

/-! # Packed power certificates for sparse homogeneous systems -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

/-- Move factors of two chosen labels into the two exponents of a cell.
Truncation only leaves more factors in the sparse label. -/
def collect (x y : ℕ) : ℕ → ℕ → Cell → Expr
  | 0, m, a => [(m,a)]
  | n+1, m, a =>
    if m % x == 0 then collect x y n (m/x) (a.prod .fst)
    else if m % y == 0 then collect x y n (m/y) (a.prod .snd)
    else [(m,a)]

def gather (p x y : ℕ) : Check.Sum → Expr
  | [] => []
  | (m,b)::f => merge (collect x y 38 m (.lit (b%(p:ℤ)).toNat)) (gather p x y f)

/-- One packed multiplier per zero polynomial. -/
def linear (p x y : ℕ) : List Check.Sum → List Codes → Expr
  | f::fs, l::ls => merge (mul (gather p x y f) (load l)) (linear p x y fs ls)
  | _, _ => []

def provePower (p x y : ℕ) (fs : List Check.Sum) (m k : ℕ) (cs : List Codes) : Bool :=
  vanish p (merge (gather p x y [(m^k,1)]) (linear p x y fs cs))

variable {K : Type*} [Field K] {σ : ℕ → K} {p x y m k : ℕ} {a : Cell} {u : K}
    {fs : List Check.Sum} {cs : List Codes}

theorem collect_ok (h : a.Encodes (value σ x) (value σ y) u) (n m : ℕ) :
    Means σ (value σ x) (value σ y) (collect x y n m a) (value σ m*u) := by
  induction n generalizing a u m with
  | zero => exact Means.single h m
  | succ n ih =>
    rw [collect]
    split
    · rename_i he
      have hm := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (eq_of_beq he))
      have hh := ih (h.mul (Cell.fst_ok _ _)) (m/x)
      rwa [mul_comm u,← mul_assoc,← value_mul,hm] at hh
    split
    · rename_i he
      have hm := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (eq_of_beq he))
      have hh := ih (h.mul (Cell.snd_ok _ _)) (m/y)
      rwa [mul_comm u,← mul_assoc,← value_mul,hm] at hh
    exact Means.single h m

variable [CharP K p]

theorem gather_ok (σ : ℕ → K) (hp : 0 < p) (x y : ℕ) (f : Check.Sum) :
    Means σ (value σ x) (value σ y) (gather p x y f) (Check.eval σ f) := by
  induction f with
  | nil => exact .nil
  | cons t f ih =>
    obtain ⟨m,b⟩ := t
    rw [gather,Check.eval,← Packed.char_cast hp b,mul_comm _ (value σ m)]
    exact (collect_ok (Cell.lit_ok _ _ _) _ _).add ih

theorem linear_zero (hp : 0 < p) (x y : ℕ) (h : Zeroes σ fs) (cs : List Codes) :
    Means σ (value σ x) (value σ y) (linear p x y fs cs) 0 := by
  induction fs generalizing cs with
  | nil => exact .nil
  | cons f fs ih =>
    cases cs with
    | nil => exact .nil
    | cons l ls =>
      obtain ⟨u,hu⟩ := load_ok σ (value σ x) (value σ y) l
      have he := ((gather_ok σ hp x y f).prod hu).add
        (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) ls)
      rw [h f List.mem_cons_self,zero_mul,zero_add] at he
      exact he

theorem power_zero (h : Zeroes σ fs) (hp : 0 < p) (hq : p ≤ 64)
    (he : provePower p x y fs m k cs = true) : value σ m = 0 := by
  have hv := ((gather_ok σ hp x y [(m^k,1)]).add (linear_zero hp x y h cs)).zero hq he
  simp only [Check.eval,Int.cast_one,one_mul,add_zero,Check.value_pow] at hv
  exact eq_zero_of_pow_eq_zero hv

end J2.Check.Lanes
