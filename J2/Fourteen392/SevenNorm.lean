module

public import J2.Fourteen392.SevenShape

/-! # 单根多项式的范数与 Frobenius 证书 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Seven
open Check Check.Packed

variable {K : Type*} [Field K] [CharP K 29] {σ : ℕ → K}

variable {q g a d : Codes} {i j l k n : ℕ} {w f : Word} {u z : K} {cs : HalfPowers}

def wide (s : Codes) : Expr := s.map fun p => (p.1,read 72 p.2)

omit [CharP K 29] in
theorem wide_ok (σ : ℕ → K) (s : Codes) : ∃ t, Means σ 11 (wide s) t := by
  induction s with
  | nil => exact ⟨0,rfl⟩
  | cons p s ih =>
    obtain ⟨_,hs⟩ := ih
    exact ⟨_,_,_,read_ok _ _ _ _,hs,rfl⟩

/-- Fold the norm identity A·g + D·q = R·S·T over the parameter. -/
def normCheck (q g a d : Codes) (i j l : ℕ) :=
  vanish 29 (merge (Packed.mul (wide a) (load g)) (merge (Packed.mul (wide d) (load q))
    [(1,prod (neg 29) (prod (read 64 i) (prod (read 64 j) (read 64 l))))]))

theorem norm_zero (hq : eval σ (unpack 11 q) = 0) (hg : eval σ (unpack 11 g) = 0)
    (he : normCheck q g a d i j l = true) :
    eval σ (digits 11 64 i) = 0 ∨ eval σ (digits 11 64 j) = 0 ∨ eval σ (digits 11 64 l) = 0 := by
  obtain ⟨_,ha⟩ := wide_ok σ a
  obtain ⟨_,hd⟩ := wide_ok σ d
  have h := Means.atom 1 ((neg_ok (by decide : 0 < 29) (value σ 11)).mul
    ((read_ok σ 11 64 i).mul ((read_ok σ 11 64 j).mul (read_ok σ 11 64 l))))
  have ht := ((ha.mul (load_ok σ 11 g)).merge ((hd.mul (load_ok σ 11 q)).merge h)).zero he
  simpa only [hq,hg,mul_zero,zero_add,value_one,one_mul,neg_one_mul,neg_eq_zero,mul_eq_zero] using ht

/-- Squaring a remainder of degree below 50 needs up to 100 coefficient slots. -/
def checkLong (w : Word) := w.2 < Packed.base && divisible 29 100 w.1

theorem long_zero (h : Encodes z w u) (he : checkLong w = true) : u = 0 := by
  obtain ⟨f,h₁,h₂,rfl⟩ := h
  rw [checkLong,Bool.and_eq_true,decide_eq_true_eq,← h₁,← h₂] at he
  exact Packed.eval_zero z f he.1 he.2

def verify (f : Word) : ℕ → Word → HalfPowers → Bool
  | n,r,[] => n == 1 && checkLong (plus r (prod (neg 29) indet))
  | n,r,(s,b)::cs =>
    checkLong (plus (squareBit n (read 64 s)) (plus (prod (neg 29) r) (prod (read 64 b) f))) &&
      verify f (n/2) (read 64 s) cs

theorem verify_ok (hf : Encodes (value σ 11) f 0) (hu : Encodes (value σ 11) w u)
    (he : verify f n w cs = true) : u = value σ 11 ^ n := by
  induction cs generalizing n w u with
  | nil =>
    rw [verify,Bool.and_eq_true,beq_iff_eq] at he
    have hz := long_zero (hu.add ((neg_ok (by decide : 0 < 29) _).mul (variable_word _))) he.2
    rw [he.1,pow_one]
    simpa [sub_eq_add_neg,← sub_eq_zero] using hz
  | cons t cs ih =>
    obtain ⟨s,b⟩ := t
    rw [verify,Bool.and_eq_true] at he
    have hv := read_ok σ 11 64 s
    rw [ih hv he.2] at hv
    have hz := long_zero ((square_ok hv).add (((neg_ok (by decide : 0 < 29) _).mul hu).add
      ((read_ok σ 11 64 b).mul hf))) he.1
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz : value σ 11 ^ n-u = 0)).symm

theorem fixed (hi : eval σ (digits 11 64 i) = 0)
    (he : verify (read 64 i) (29^k) indet cs = true) : value σ 11 ^ (29^k : ℕ) = value σ 11 := by
  have hf := read_ok σ 11 64 i
  rw [hi] at hf
  exact (verify_ok hf (variable_word _) he).symm

theorem projected {r : Combo} {ci cj cl : HalfPowers}
    (hp : modProof 29 (source q) (0,0,unpack 11 g) r = true)
    (he : normCheck q g a d i j l = true)
    (hi : verify (read 64 i) (29^k) indet ci = true)
    (hj : verify (read 64 j) (29^k) indet cj = true)
    (hl : verify (read 64 l) (29^k) indet cl = true)
    (h : Zeroes σ list37) (hr : eval σ rootEq = 0) (hq : eval σ (unpack 11 q) = 0) :
    value σ 11 ^ (29^k : ℕ) = value σ 11 := by
  have hs : Zeroes σ (source q) := (h.cons hr).cons hq
  have hg : eval σ (unpack 11 g) = 0 := hs.modProof hp
  rcases norm_zero hq hg he with ht|ht|ht
  · exact fixed ht hi
  · exact fixed ht hj
  exact fixed ht hl

end J2.Fourteen392.Seven
