module

public import J2.Check.PackedStage

/-! # A long product check over the degree 56 algebra

Two degree-55 representatives can have product of degree 110. Permit
128 coefficient places while keeping the usual no-carry bound. -/

@[expose] public section
namespace J2.TwentyFour396.Seven
open Check Check.Packed

variable {K : Type*} [Field K] [CharP K 43] {σ : ℕ → K}
    {t u : K} {m k H : ℕ} {a : Word} {s : Expr} {ps : List Expr} {c : Witness}

def test (a : Word) : Bool := a.2 < base && divisible 43 128 a.1

theorem test_ok (ha : Encodes t a u) (he : test a = true) : u = 0 := by
  obtain ⟨f,h₁,h₂,rfl⟩ := ha
  rw [test,Bool.and_eq_true,decide_eq_true_eq,← h₁,← h₂] at he
  exact eval_zero t f he.1 he.2

def checkAll (s : Expr) : Bool := s.all fun x => test x.2

theorem checkAll_ok (h : Means σ k s u) (ht : checkAll s = true) : u = 0 := by
  induction s generalizing u with
  | nil => exact h
  | cons a s ih =>
    obtain ⟨n,b⟩ := a
    obtain ⟨x,y,hb,hy,rfl⟩ := h
    rw [checkAll,List.all_cons,Bool.and_eq_true] at ht
    rw [test_ok hb ht.1,ih hy ht.2,mul_zero,zero_add]

def cancel (H : ℕ) (ps : List Expr) (m : ℕ) (c : Witness) : Bool :=
  checkAll (merge (slot m) (merge (Packed.combine ps c.1) (scale 1 (read 64 H) (load c.2))))

theorem cancel_ok (h : Relations σ k ps)
    (hH : eval σ (digits k 64 H) = 0) (hc : cancel H ps m c = true) :
    value σ m = 0 := by
  have ht := (slot_ok σ k m).merge
    ((h.combine c.1).merge ((load_ok σ k c.2).scale 1 (read_ok σ k 64 H)))
  have hh := checkAll_ok ht hc
  rwa [hH,mul_zero,zero_mul,add_zero,add_zero] at hh

end J2.TwentyFour396.Seven
