module

public import J2.Check.PackedFrobenius

/-! # Frobenius on the 42 possible values of the 7:8 angular parameter -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open Check Check.Packed

variable {K : Type*} [Field K] [CharP K 47]
    {u : K} {n : ℕ}

variable {σ : ℕ → K} {k : ℕ} {f r : Word} {cs : HalfPowers}

def verify (f : Word) : ℕ → Word → HalfPowers → Bool
  | n,r,[] => n == 1 && check 47 (plus r (prod (neg 47) indet))
  | n,r,(s,q)::cs =>
    check 47 (plus (squareBit n (read 64 s)) (plus (prod (neg 47) r) (prod (read 64 q) f))) &&
      verify f (n/2) (read 64 s) cs

theorem verify_ok (hf : Encodes (value σ k) f 0) (hu : Encodes (value σ k) r u)
    (he : verify f n r cs = true) : u = value σ k ^ n := by
  induction cs generalizing n r u with
  | nil =>
    rw [verify,Bool.and_eq_true,beq_iff_eq] at he
    have hz := (hu.add ((neg_ok (by decide : 0 < 47) _).mul (variable_word _))).zero he.2
    rw [he.1,pow_one]
    simpa [sub_eq_add_neg,← sub_eq_zero] using hz
  | cons t cs ih =>
    obtain ⟨s,q⟩ := t
    rw [verify,Bool.and_eq_true] at he
    have hv := read_ok σ k 64 s
    rw [ih hv he.2] at hv
    have hz := ((square_ok hv).add (((neg_ok (by decide : 0 < 47) _).mul hu).add
      ((read_ok σ k 64 q).mul hf))).zero he.1
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz : value σ k ^ n-u = 0)).symm

omit [CharP K 47] in
theorem fixed_digits (φ : K →+* K) (h : φ (value σ k) = value σ k) (i j : ℕ) :
    φ (eval σ (digits k i j)) = eval σ (digits k i j) := by
  induction i generalizing j with
  | zero => simp [digits,eval]
  | succ i ih =>
    rw [digits]
    split
    · simp [eval]
    rw [eval_emit,eval_times,value_one,Int.cast_one,Int.cast_natCast,map_add,map_mul,map_mul,
      map_mul,map_natCast,map_one,h,ih]

end J2.ThreeNinetyFive.Seventh
