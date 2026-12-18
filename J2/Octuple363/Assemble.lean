module

public import J2.Octuple363.Powers
public import J2.Octuple363.Samples

/-! # The finite chart on the two scaled columns -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {P Q R : Plane K} {u v : ℕ} {a : K} {L : ℕ → Plane K}

theorem chart_first (P Q : Plane K) (L : ℕ → Plane K) (a : K) :
    chartList P Q L a 0 = read 56 P := by simp [chartList,powers,raised]

theorem chart_second (P Q : Plane K) (L : ℕ → Plane K) (a : K) :
    chartList P Q L a 1 = read 88 Q := by simp [chartList,powers,raised]

theorem chart_sparse (hg : entry Q 32 1 = 0) (_hm : m ≤ 6)
    (h : chartList P Q L a t k m ≠ 0) : Cell t k m := by
  by_cases ht : t ≤ 1
  · interval_cases t
    · rw [chart_first,read] at h
      split at h
      · simpa only [Cell,ite_true] using ‹m ≤ 4*k ∧ 11*k ≤ 56+3*m›
      contradiction
    rw [chart_second,read] at h
    split at h
    · rename_i he
      simp only [Cell,one_ne_zero,ite_false,ite_true]
      exact ⟨he.1,he.2,by rintro ⟨rfl,rfl⟩; exact h hg⟩
    contradiction
  rw [chartList,ite_eq_right ht] at h
  simp only [Cell,show t ≠ 0 by omega,show t ≠ 1 by omega,ite_false]
  split_ifs at h ⊢ <;> simp_all only [clip,ne_eq]
  all_goals split at h <;> simp_all

theorem chart_divide (hp : Lower 56 P) (hn : 1 ≤ n) (hn' : n ≤ 4) (hc : Cut n k m)
    (hl : Lower (8+8*n) (L n))
    (he : x K^(3*n+3) ∣ y K^8*Q^(2*n)-P^(3*n)*L n) :
    chartList P Q L a (6+n) k m =
      productRow (chartList P Q L a (2+n)) (chartList P Q L a (10+n)) k m := by
  obtain ⟨h₁,h₂,h₃⟩ := chart_rows (P := P) (Q := Q) (X := L) (a := a) hn hn'
  rw [(h₂ k m).2.2 hc,product_clip h₁ h₃ hc,raised,raised,productRow,
    ← read_product (lower_power hp _) hl]
  let i := 4*k-m
  let j := (2*n)*88+3*m-11*k
  unfold Cut at hc
  have hx : At (2*n*88) k m i j := by unfold At i j; omega
  have hy : At (3*n*56+(8+8*n)) k m i (j+8) := by unfold At i j; omega
  rw [hx.read_eq,hy.read_eq,← coeffX_coeff _ _ (j+8),← coeffX_eq he (by dsimp [i]; omega),
    coeffX_coeff,← slice_coeff,← slice_coeff,Moment.slice_y]

theorem chart_laws (he : entry (L 4) 12 7 = 0 ∨ entry (L 1) 4 5 = 0 ∨
      (∀ n, 1 ≤ n → n ≤ 3 → entry (L n) (3*n+1) 6 = 0) ∧
      ∀ n, 1 ≤ n → n ≤ 4 → entry (L n) (3*n+2) 3 + a*entry (L n) (3*n+1) 5 = 0) :
    Laws (chartList P Q L a) := by
  have h (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) := (chart_rows (P := P) (Q := Q) (X := L)
    (a := a) hn hn').2.2
  rcases he with h₄|h₁|⟨hu,hv⟩
  · left
    rw [((h 4 (by decide) (by decide)) 3 0).2.2 (by decide)]
    exact h₄
  · right; left
    rw [((h 1 (by decide) (by decide)) 1 0).2.2 (by decide)]
    exact h₁
  right; right
  constructor
  · intro n hn hn'
    rw [((h n hn (by omega)) _ _).2.2 (by unfold Cut; omega)]
    rw [At.read_eq (i := 3*n+1) (j := 6) (by unfold At; omega)]
    exact hu n hn hn'
  intro n hn hn'
  rw [((h n hn hn') _ _).2.2 (by unfold Cut; omega),
      ((h n hn hn') n (n-1)).2.2 (by unfold Cut; omega)]
  rw [At.read_eq (i := 3*n+2) (j := 3) (by unfold At; omega),
      At.read_eq (i := 3*n+1) (j := 5) (by unfold At; omega)]
  exact hv n hn hn'

end J2.Octuple363
