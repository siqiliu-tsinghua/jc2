module

public import J2.Check.Lanes.Byte
public import J2.Check.ProjectiveScale

/-! # Specializing a weight-one coordinate before packed coefficient arithmetic -/

@[expose] public section
noncomputable section
namespace J2.Check

def strip (z : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m => if m % z == 0 then strip z n (m / z) else m

def atOne (z n : ℕ) (f : Sum) : Sum := f.map fun t => (strip z n t.1,t.2)

variable {K : Type*} [Field K] {σ : ℕ → K} {z : ℕ} {fs : List Sum}

theorem value_strip (h : value σ z = 1) (n m : ℕ) : value σ (strip z n m) = value σ m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [strip]
    split
    · rename_i he
      have hv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (eq_of_beq he))
      rw [ih]
      conv_rhs => rw [← hv,value_mul,h,mul_one]
    rfl

theorem eval_atOne (h : value σ z = 1) (n : ℕ) (f : Sum) :
    eval σ (atOne z n f) = eval σ f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    obtain ⟨m,b⟩ := t
    change eval σ ((strip z n m,b)::atOne z n f) = _
    rw [eval,value_strip h,ih,eval]

theorem Zeroes.atOne (h : Zeroes σ fs) (hz : value σ z = 1) (n : ℕ) :
    Zeroes σ (fs.map (Check.atOne z n)) := by
  intro f hf
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
  rw [eval_atOne hz,h _ hq]

/-- On the chart z ≠ 0 the equations can be tested with z = 1.
    The rows are passed directly to the packed arithmetic. -/
theorem Zeroes.off_chart {p n x y : ℕ} [CharP K p] {l : List ℕ} {w : ℕ → ℕ}
    {cs : List Lanes.Codes} (h : Zeroes σ fs) (hp : 0 < p) (hq : p ≤ 256)
    (hg : graded l w n fs = true) (hz : z ∈ l) (hw : w z = 1)
    (he : Lanes.bezout p (Lanes.pack p x y (fs.map (Check.atOne z n))) cs = true) :
    value σ z = 0 := by
  by_contra hn
  obtain ⟨τ,ht,hu⟩ := h.normalize hg hz hw hn
  exact Lanes.byte_false (ht.atOne hu n) hp hq he

end J2.Check
