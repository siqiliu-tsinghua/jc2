module

public import J2.Check.Block

/-! # Removing a square or a known nonzero factor from a checked row relation -/

@[expose] public section
namespace J2.Check

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K} {S : System} {db : Book}
  {l : Lines} {f : Fact} {p : Sum} {c : ℤ} {lin : Combo} {d : ℕ} {r : Row}

theorem Solution.factor (h : Solution σ S) (hd : Holds σ db)
    (he : checks (lines S db l) (0,1,mul p (form f)) c lin = true) :
    eval σ p * eval σ (form f) = 0 := by
  have hh := (h.rows hd (l := l) rfl).check he
  rw [← eval_mul]
  exact hh

theorem Solution.square (h : Solution σ S) (hd : Holds σ db)
    (he : checks (lines S db l) (0,1,mul (form f) (form f)) c lin = true) :
    Holds σ (f::db) :=
  hd.cons (mul_self_eq_zero.mp (h.factor hd he))

theorem Solution.cancel (h : Solution σ S) (hd : Holds σ db) (hn : eval σ p ≠ 0)
    (he : checks (lines S db l) (0,1,mul p (form f)) c lin = true) :
    Holds σ (f::db) :=
  hd.cons ((mul_eq_zero.mp (h.factor hd he)).resolve_left hn)

theorem Holds.row_ne (h : Holds σ db) (hr : rowValue σ r ≠ 0) (hd : d ≠ 0)
    (he : Check.expand db d r = times (1,c) (mul p p)) : eval σ p ≠ 0 := by
  intro hz
  have hh := h.expand d r
  rw [he,eval_times,eval_mul,hz,mul_zero,mul_zero] at hh
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd) hr hh.symm

theorem Holds.row_zero (h : Holds σ db) (hd : d ≠ 0)
    (he : Check.expand db d r = []) : rowValue σ r = 0 := by
  have hh := h.expand d r
  rw [he,eval] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr hd)

omit [CharZero K] in
theorem Holds.keep {db' : Book} (h : Holds σ db)
    (he : db'.all (fun v => db.contains v) = true) : Holds σ db' := by
  intro f hf
  exact h f (List.contains_iff_mem.mp (List.all_eq_true.mp he f hf))

end J2.Check
