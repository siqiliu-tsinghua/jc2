module

public import J2.Octuple363.Words
public import J2.Octuple363.Angle
public import J2.Check.Labels

/-! # Evaluation of the first twelve angular equations -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K} {T : Charts K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


def small (T : Charts K) : ℕ → K
  | 2 => T 0 2 0
  | 3 => T 0 3 0
  | 5 => T 0 4 0
  | 7 => T 0 5 0
  | 11 => T 0 1 1
  | 13 => T 0 1 2
  | 17 => T 0 1 3
  | 19 => T 0 1 4
  | 23 => T 0 2 5
  | 29 => T 0 2 6
  | 31 => T 15 1 3
  | _ => 0

def assign (T : Charts K) (x : ℕ) :=
  if x < 67 then small T x else T (Check.decode x/10%2) (Check.decode x%10) (Check.decode x/20)

def key (t i j : ℕ) := Check.label ((j*2+t)*10+i)

theorem key_ok (T : Charts K) {t : ℕ} (ht : t ≤ 1) (hi : i ≤ 9) (hj : j ≤ 6) :
    value (assign T) (key t i j) = T t i j := by
  have hp := Check.label_mono.monotone (Nat.zero_le ((j*2+t)*10+i))
  change 67 ≤ key t i j at hp
  unfold key at hp ⊢
  rw [value_prime _ (Check.labels_ok _ (by omega : (j*2+t)*10+i < 1536)).1,
    assign,ite_eq_right (not_lt_of_ge hp),Check.decode,
    Function.leftInverse_invFun Check.label_mono.injective]
  congr 1 <;> omega

theorem root_zero (σ : ℕ → K) : root σ 0 = 0 := by simp [root]
theorem root_one (σ : ℕ → K) : root σ 1 = 1 := by
  simp [root]

def topF (c : ℕ) : ℕ → Expr
  | 0 => [(1,lit 1)]
  | 1 => [(1,lit c)]
  | 2 => [(1,indet)]
  | 3 => [(3,lit 1)]
  | 4 => [(5,lit 1)]
  | 5 => [(7,lit 1)]
  | _ => []

theorem top_ok (h : Scheme T) (ha : T 0 1 0 = (n:K)) (i : ℕ) :
    Holds (assign T) (topF n i) (T 0 i 0) := by
  rcases lt_or_ge i 6 with hi|hi
  · interval_cases i
    · rw [h.first]; exact ⟨1,0,word_one _,rfl,by simp [value_one]⟩
    · rw [ha]; exact ⟨_,0,constant _ _,rfl,by simp [value_one]⟩
    · exact ⟨_,0,variable_word _,rfl,by rw [value_one,one_mul,add_zero,
          value_prime _ (by decide : Nat.Prime 2)];rfl⟩
    · simpa [Holds,value_prime _ (by decide : Nat.Prime 3),assign,small,topF] using atom (assign T) 3
    · simpa [Holds,value_prime _ (by decide : Nat.Prime 5),assign,small,topF] using atom (assign T) 5
    simpa [Holds,value_prime _ (by decide : Nat.Prime 7),assign,small,topF] using atom (assign T) 7
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.left _ (by omega)

def topLine (F G : ℕ → Expr) (k : ℕ) :=
  total (k+1) fun i => coeff (Fold.jacWeight 7 11 i 0 (k-i) 0) (mul (F i) (G (k-i)))

variable [CharP K 59] {F G : ℕ → Expr} {g : ℕ → K}

theorem line_ok (hf : ∀ i, Holds σ (F i) (T 0 i 0))
    (hg : ∀ i, Holds σ (G i) (g i)) (k : ℕ) :
    Holds σ (topLine F G k) (bracket (T 0) (fun i _ => g i) k 0) := by
  simp only [topLine,bracket,Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero]
  apply total_ok
  intro i _
  rw [mul_assoc]
  exact coeff_ok _ ((hf _).mul (hg _))

theorem recover (h : Scheme T) (hg : g 0 = 1)
    (hr : ∀ i, 0 < i → i ≤ 8 → bracket (T 0) (fun i _ => g i) i 0 = 0) :
    ∀ i ≤ 8, T 1 i 0 = g i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i = 0
    · subst i; exact h.second.trans hg.symm
    have hr' := hr i (by omega) hi
    have hv := h.jac i 0 (by decide) (by omega)
    let G' := fun j (_ : ℕ) => T 1 j 0-g j
    have hz : bracket (T 0) G' i 0 = 0 := by
      simp only [bracket,Fold.row,G',Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,
        mul_sub,Finset.sum_sub_distrib] at *
      rw [hr',hv,sub_self]
    simp only [bracket,Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at hz
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),h.first,
      mul_one,Nat.sub_zero] at hz
    · have hn : Fold.coeffs (K := K) (Fold.jacWeight 7 11) 0 0 i 0 ≠ 0 := by
        have hw := Good.natCast_nonzero (K := K) (by decide : 0 < 7) (by decide : 7 < 59)
        have hx := Good.natCast_nonzero (K := K) (by omega : 0 < i) (by omega : i < 59)
        rw [Fold.coeffs,Fold.jacWeight]
        push_cast
        convert neg_ne_zero.mpr (mul_ne_zero hw hx) using 1
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
    intro a _ ha
    simp only [G',ih _ (by omega : i-a < i) (by omega),sub_self,mul_zero]

end Verify

end J2.Octuple363
