module

public import J2.Check.Local
public import J2.Check.Labels
public import J2.Check.Block
public import J2.Local.Change
public import J2.Check.Target

/-! # Coefficient tables on a single inward face

Only values on the prescribed supporting line are read. The weight
bound removes every cross term with one factor off the line.
-/

@[expose] public section
open MvPolynomial
namespace J2.Check

def slots (s h a b : ℕ) : Table := fun i j =>
  if b*i+a*j = h then (label (s+i),1) else (0,0)

def convolution (p q : Table) (c : ℤ) (i j : ℕ) : Row :=
  (List.range (i+1)).flatMap fun b =>
    (List.range (j+1)).flatMap fun a => pairRow (p b a) (q (i-b) (j-a)) c

variable {K : Type*} [Field K] {P Q : Plane K} {s t h k i j a b : ℕ}
    {σ : ℕ → K} {u v : K}

structure OnFace (σ : ℕ → K) (P : Plane K) (s h a b : ℕ) (u : K) : Prop where
  low : Bound (inward a b) P (-(h:ℤ))
  read : ∀ i j, b*i+a*j = h → value σ (label (s+i)) = u*entry P i j

def scalar (σ : ℕ → K) (p : Table) (i j : ℕ) :=
  ((p i j).2:K)*value σ (p i j).1

namespace OnFace

theorem zero (p : OnFace σ P s h a b u) (hl : b*i+a*j < h) : entry P i j = 0 := by
  by_contra hn
  have hh := p.low _ (mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at hh
  omega

theorem slot (p : OnFace σ P s h a b u) (hl : b*i+a*j ≤ h) :
    scalar σ (slots s h a b) i j = u*entry P i j := by
  rcases hl.eq_or_lt with he|he
  · simp [scalar,slots,he,p.read i j he]
  · simp [scalar,slots,he.ne,p.zero he]

theorem product (p : OnFace σ P s h a b u) (q : OnFace σ Q t k a b v)
    (hl : b*i+a*j ≤ h+k) {l m : ℕ} (hi : l ≤ i) (hj : m ≤ j) :
    scalar σ (slots s h a b) l m * scalar σ (slots t k a b) (i-l) (j-m) =
      (u*v)*(entry P l m*entry Q (i-l) (j-m)) := by
  have he : b*l+a*m+(b*(i-l)+a*(j-m)) = b*i+a*j := by
    rw [add_add_add_comm,← mul_add,← mul_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
  by_cases h₁ : b*l+a*m ≤ h
  · rw [p.slot h₁]
    by_cases h₂ : b*(i-l)+a*(j-m) ≤ k
    · rw [q.slot h₂]; ring
    · rw [p.zero (by omega)]; ring
  · rw [q.slot (by omega),q.zero (by omega)]; ring

theorem mul (p : OnFace σ P s h a b u) (q : OnFace σ Q t k a b v)
    (hl : b*i+a*j ≤ h+k) (c : ℤ) :
    rowValue σ (convolution (slots s h a b) (slots t k a b) c i j) =
      (c:K)*(u*v)*entry (P*Q) i j := by
  rw [entry_mul]
  simp only [convolution,row_range,row_pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl'
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_assoc,← scalar,← scalar,p.product q hl (Nat.le_of_lt_succ (Finset.mem_range.mp hl'))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  ring

theorem bracket (p : OnFace σ P s h a b u) (q : OnFace σ Q t k a b v)
    (hl : b*i+a*j ≤ h+k) (r e : ℤ) :
    rowValue σ (localRow r e (slots s h a b) (slots t k a b) i j) =
      (u*v)*entry (y K*localJac r e P Q) i j := by
  have he : y K*localJac r e P Q = radial r P*(X 1*pderiv 1 Q) -
      (X 1*pderiv 1 P)*radial e Q := by unfold localJac y; ring
  rw [he,entry_sub,entry_mul,entry_mul]
  simp only [localRow,row_range,row_pair,entry_euler,entry_radial,idx_right,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro l hl'
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_assoc,← scalar,← scalar,p.product q hl (Nat.le_of_lt_succ (Finset.mem_range.mp hl'))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hm))]
  ring

end OnFace
end J2.Check
