module

public import J2.Fold.Rows
public import J2.Check.Grouped

/-! # Integral recurrence for the pure corner of a folded Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Fold
open Check

variable {K : Type*} [Field K] {σ : ℕ → K} {r s k t : ℕ} {F G : Series K}

structure Head (r s : ℕ) (F G : Series K) : Prop where
  left : F 0 0 = 1
  right : G 0 0 = 1
  eqn : ∀ j : ℕ, j ≤ k → row F G (coeffs (jacWeight r s)) j 0 = 0

theorem Head.next (h : Head (k := k) r s F G) {a : ℕ} (ha : a+1 ≤ k) :
    ∑ i ∈ Finset.range (a+1), ((s:K)*(i+1)-r*↑(a-i:ℕ))*F (i+1) 0*G (a-i) 0 =
      r*((a:K)+1)*G (a+1) 0 := by
  have he := h.eqn _ ha
  simp only [row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,coeffs,jacWeight,Int.cast_add,
    Int.cast_mul,Int.cast_sub,Int.cast_natCast] at he
  rw [Finset.sum_range_succ',h.left,Nat.sub_zero] at he
  simp only [Nat.succ_sub_succ_eq_sub,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at he
  have hb : ∀ i : ℕ, ((r:K)-0)*(s-↑(a-i:ℕ))+(0-(s:K))*(r-((i:K)+1)) =
      (s:K)*(i+1)-r*↑(a-i:ℕ) := by intro i; ring
  simp only [hb] at he
  linear_combination he

namespace Corner

def den (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => r*(a+1)*den r a

theorem den_dvd {j : ℕ} (h : j ≤ k) : den r j ∣ den r k := by
  induction k,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ i _ ih => exact ih.trans (by rw [den]; exact dvd_mul_left _ _)

def step (r s : ℕ) (p : ℕ → ℕ) (a : ℕ) (l : List Check.Sum) :=
  foldSums ((List.range (a+1)).map fun i =>
    times (p (i+1), ((s:ℤ)*(i+1)-r*↑(a-i:ℕ))*(↑(den r a/den r (a-i):ℕ)))
      (l[a-i]?.getD []))

def numerators (r s : ℕ) (p : ℕ → ℕ) : ℕ → List Check.Sum
  | 0 => [[(1,1)]]
  | a+1 => let l := numerators r s p a; l ++ [step r s p a l]

theorem fold_eval (σ : ℕ → K) (f : ℕ → Check.Sum) (a : ℕ) :
    Check.eval σ (foldSums ((List.range a).map f)) =
      ∑ i ∈ Finset.range a, Check.eval σ (f i) := by
  have h (l : List Check.Sum) : Check.eval σ (foldSums l) = (l.map (Check.eval σ)).sum := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [foldSums,eval_add,ih,List.map_cons,List.sum_cons]
  rw [h,List.map_map]
  induction a with
  | zero => simp
  | succ a ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

variable {p : ℕ → ℕ} {l : List Check.Sum}

theorem step_eval (h : Head (k := k) r s F G) (hp : ∀ i, value σ (p i) = F i 0)
    {a : ℕ} (ha : a+1 ≤ k) (hl : ∀ i ≤ a, Check.eval σ (l[i]?.getD []) = den r i*G i 0) :
    Check.eval σ (step r s p a l) = den r (a+1)*G (a+1) 0 := by
  rw [step,fold_eval,den,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    mul_comm _ (↑(den r a):K),mul_assoc,← h.next ha,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_times,hp,hl _ (Nat.sub_le _ _)]
  have he := congrArg (Nat.cast : ℕ → K) (Nat.div_mul_cancel
    (den_dvd (r := r) (Nat.sub_le a i)))
  rw [Nat.cast_mul] at he
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one]
  linear_combination ((s:K)*(i+1)-r*↑(a-i:ℕ))*F (i+1) 0*G (a-i) 0*he

theorem length (r s a : ℕ) (p : ℕ → ℕ) : (numerators r s p a).length = a+1 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [numerators,ih]

theorem eval_rows (h : Head (k := k) r s F G) (hp : ∀ i, value σ (p i) = F i 0)
    {a : ℕ} (ha : a ≤ k) :
    ∀ i ≤ a, Check.eval σ ((numerators r s p a)[i]?.getD []) = den r i*G i 0 := by
  induction a with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [numerators,Check.eval,value_one,den,h.right]
  | succ a ih =>
    intro i hi
    rw [numerators]
    rcases hi.eq_or_lt with rfl|hi
    · rw [List.getElem?_append_right (by rw [length]),length,Nat.sub_self]
      exact step_eval h hp ha (ih (by omega))
    rw [List.getElem?_append_left (by rwa [length])]
    exact ih (by omega) i (by omega)

end Corner

theorem Head.obstruction (h : Head (k := k) r s F G)
    {p : ℕ → ℕ} (hp : ∀ i, value σ (p i) = F i 0)
    {m : ℕ} (hg : ∀ i, m < i → G i 0 = 0) (hm : m ≤ k)
    {a : ℕ} (ha : a+1 ≤ k) (ha' : m ≤ a) :
    Check.eval σ (Corner.step r s p a (Corner.numerators r s p m)) = 0 := by
  rw [Corner.step_eval h hp ha,hg _ (by omega),mul_zero]
  intro i _
  rcases le_or_gt i m with hi|hi
  · exact Corner.eval_rows h hp hm i hi
  rw [List.getElem?_eq_none (by rw [Corner.length]; omega),hg i hi,mul_zero]
  rfl

end J2.Fold
