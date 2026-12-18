module

public import J2.Twelve375.Tidy
public import J2.Check.Shear
public import J2.Check.Local
public import J2.Check.Labels
public import J2.Check.Substitute

/-! # Integer coefficient rows for the right side of the bracket equation -/

@[expose] public section
noncomputable section
namespace J2.Twelve375
open MvPolynomial Poles Residue
open scoped Classical

open Check
variable {K : Type*} [Field K] {P Q U V H R : Plane K} {z a b c J : K}
  {f : Polynomial K} {i j k m n : ℕ}
variable {t : Jet K} {d : K}

theorem line_expand (H d : K) (m n : ℕ) :
    C H*(x K^m*y K)*line d^n =
      ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n-a+1),
        C (H*(n.choose a:K)*((n-a).choose b:K)*d^a*(-1)^b)*(x K^(m+a)*y K^(1+b)) := by
  rw [line,add_comm (1-y K),add_pow]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sub_eq_neg_add,add_pow]
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast,one_pow,pow_add,mul_pow]
  ring

theorem line_entry (H d : K) (m n i j : ℕ) :
    entry (C H*(x K^m*y K)*line d^n) i j =
      if m ≤ i ∧ 1 ≤ j ∧ i-m ≤ n ∧ j-1 ≤ n-(i-m) then
        H*(n.choose (i-m):K)*((n-(i-m)).choose (j-1):K)*d^(i-m)*(-1)^(j-1)
      else 0 := by
  rw [line_expand]
  simp only [entry_sum,entry_monomial]
  split_ifs with hh
  · rw [Finset.sum_eq_single_of_mem (i-m) (by rw [Finset.mem_range]; omega)]
    · rw [Finset.sum_eq_single_of_mem (j-1) (by rw [Finset.mem_range]; omega)]
      · rw [ite_eq_left (by omega)]
      intro b _ hb
      rw [ite_eq_right (by omega)]
    intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right (by omega)]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.mem_range] at ha hb
  rw [ite_eq_right (by omega)]

def Jet.coef (t : Jet K) : ℕ → K
  | 0 => 1
  | 2 => t.a
  | 3 => t.b
  | 4 => t.c
  | 5 => t.d
  | 6 => t.e
  | _ => 0

def power (m : ℕ) := if m = 0 then 5 else 6-m

theorem Jet.sum (t : Jet K) (Y : Plane K) :
    t.shape (x K) Y = ∑ a ∈ Finset.range 7, C (t.coef a)*x K^a*Y^(power a) := by
  simp [Finset.sum_range_succ,Jet.coef,power,Jet.shape]

theorem sum_shape (t : Jet K) (d J : K) :
    y K*(C J*(x K^10*t.shape (x K) (line d)^2)) =
      ∑ a ∈ Finset.range 7, ∑ b ∈ Finset.range 7,
        C (J*t.coef a*t.coef b)*(x K^(10+a+b)*y K)*line d^(power a+power b) := by
  rw [t.sum,sq (∑ _ ∈ _, _),Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul,map_mul,pow_add,pow_add,pow_add]
  ring

def sourceCell (a b i j : ℕ) : Check.Row :=
  let m := 10+a+b
  let n := power a+power b
  if m ≤ i ∧ 1 ≤ j ∧ i-m ≤ n ∧ j-1 ≤ n-(i-m) then
    pairRow (label 7,1) (label a*label b*label 8^(i-m),1)
      ((n.choose (i-m):ℤ)*((n-(i-m)).choose (j-1):ℤ)*(-1)^(j-1))
  else []

def sourceRow (i j : ℕ) : Check.Row :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b => sourceCell a b i j

theorem read_source {σ : ℕ → K} (ht : ∀ i < 7, value σ (label i) = t.coef i)
    (hj : value σ (label 7) = J) (hd : value σ (label 8) = d) (i j : ℕ) :
    rowValue σ (sourceRow i j) = entry (y K*(C J*(x K^10*t.shape (x K) (line d)^2))) i j := by
  rw [sum_shape]
  simp only [sourceRow,row_range,entry_sum,line_entry]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mem_range] at ha hb
  unfold sourceCell
  dsimp only
  split
  · rw [row_pair]
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_one,
      value_mul,value_pow,ht a ha,ht b hb,hj,hd]
    ring
  simp [rowValue]

end J2.Twelve375
