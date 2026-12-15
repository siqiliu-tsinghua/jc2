module

public import J2.Check.Filtered.Readout

/-! # Verified binary powering of filtered polynomial rows up to a fixed degree -/

@[expose] public section
noncomputable section
namespace J2.Check.Filtered
open Polynomial

variable {R : Type*} [CommRing R] {e : Point R} {p n i j k d : ℕ}

namespace Form

def digit (f g : Form) (k : ℕ) := if k%2 = 1 then g*g*f else g*g

def chain (p d n : ℕ) (f : Form) : ℕ → List Code → Bool
  | _, [] => false
  | k, [s] => k == 1 && check p d (n+1) (f - data n s)
  | k, s::t::ts => chain p d n f (k/2) (t::ts) &&
    check p d (n+1) (digit f (data n t) k - data n s)

theorem checked [CharP R p] (hp : 0 < p) (hq : p ≤ 64) (hz : e.z^d = 0)
    {a b : Form} (h : check p d n (a-b) = true) :
    GD.Agree n (run e a) (run e b) := by
  have hh := low hp hq hz h
  rw [run_sub] at hh
  exact hh

theorem digit_agree {f g : Form} (h : GD.Agree n (run e f^(k/2)) (run e g)) :
    GD.Agree n (run e f^k) (run e (digit f g k)) := by
  have he := h.mul h
  rw [← pow_add] at he
  rw [digit]
  split
  · rw [run_mul,run_mul]
    have ht := he.mul (.refl (run e f))
    rw [← pow_succ,show k/2+k/2+1 = k by omega] at ht
    exact ht
  rw [run_mul]
  rw [show k/2+k/2 = k by omega] at he
  exact he

theorem chain_sound [CharP R p] (hp : 0 < p) (hq : p ≤ 64) (hz : e.z^d = 0)
    {f : Form} {s : Code} {l : List Code} (hc : chain p d n f k (s::l) = true) :
    GD.Agree (n+1) (run e f^k) (row e n s) := by
  induction l generalizing k s with
  | nil =>
    rw [chain,Bool.and_eq_true,beq_iff_eq] at hc
    rw [hc.1,pow_one]
    exact checked hp hq hz hc.2
  | cons t l ih =>
    rw [chain,Bool.and_eq_true] at hc
    exact (digit_agree (g := data n t) (ih hc.1)).trans (checked hp hq hz hc.2)

/-- Strip zero entries before multiplying two projected coefficients. -/
def pick (i : ℕ) (l : Code) : Form :=
  .data 0 (l.filterMap fun t =>
    let x := t.2 / 64^i % 64
    if x = 0 then none else some (t.1,x))

theorem run_pick (e : Point R) (l : Code) (hi : i ≤ n) :
    run e (pick i l) = C ((row e n l).coeff i) := by
  induction l with
  | nil => simp [pick,row]
  | cons t l ih =>
    obtain ⟨m,b⟩ := t
    rw [pick,run_data] at ih ⊢
    rw [List.filterMap_cons,row,coeff_add,coeff_C_mul,unpack_coeff _ _ hi,map_add,map_mul,
      map_natCast,← ih]
    by_cases hb : b / 64^i % 64 = 0
    · simp only [hb,ite_true,Nat.cast_zero,mul_zero,zero_add]
    simp only [ite_eq_right hb]
    rw [row,unpack,ite_eq_left (Nat.mod_lt _ (by decide : 0 < 64))]

end Form

end J2.Check.Filtered
