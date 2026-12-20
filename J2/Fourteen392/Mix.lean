module

public import J2.Fourteen392.Amplitudes

/-! # 线性坐标与矩方程 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

structure Mix (v f : Row K) (y : K) : Prop where
  eq : dot 14 f v = y

variable {v f g : Row K} {y z : K}

theorem Mix.add (hf : Mix v f y) (hg : Mix v g z) :
    Mix v (fun j => f j + g j) (y+z) := by
  rw [← hf.eq,← hg.eq]
  constructor
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem Mix.sub (hf : Mix v f y) (hg : Mix v g z) :
    Mix v (fun j => f j - g j) (y-z) := by
  rw [← hf.eq,← hg.eq]
  constructor
  simp [dot,sub_mul,Finset.sum_sub_distrib]

theorem Mix.scale (hf : Mix v f y) (a : K) :
    Mix v (fun j => a * f j) (a*y) := by
  rw [← hf.eq]
  constructor
  simp only [dot,mul_assoc,Finset.mul_sum]

theorem Mix.zero (v : Row K) : Mix v (fun _ => 0) 0 := ⟨by simp [dot]⟩

def pick [NatCast R] (i j : ℕ) : R := if i = j then num 1 else num 0

theorem mix_pick (v : Row K) (i : ℕ) (hi : i < 14) : Mix v (pick i) (v i) := by
  constructor
  simp [dot,pick,num,hi]

def coords (S : K[X]) (d t : K) (M : Row K) (i : ℕ) :=
  if i < 7 then S.coeff i else if i = 7 then d else if i = 8 then t else t * M (i-9)

def combine [Add R] [NatCast R] : ℕ → Row R → R
  | 0, _ => num 0
  | n+1, f => combine n f + f n

theorem combine_eq (n : ℕ) (f : Row K) : combine n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [combine,num]
  | succ n ih => rw [combine,ih,Finset.sum_range_succ]

theorem mix_combine {f : ℕ → Row K} {g : Row K} {n : ℕ} (h : ∀ i < n, Mix v (f i) (g i)) :
    Mix v (fun j => combine n (fun i => f i j)) (combine n g) := by
  induction n with
  | zero => simp only [combine,num,Nat.cast_zero]; exact Mix.zero v
  | succ n ih =>
    simp only [combine]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem balance_eq (v M : Row K) (S : K[X]) (d t : K) :
    dot 6 v (fun j => coords S d t M (8+j)) = balance v M * t := by
  norm_num [dot,coords,Finset.sum_range_succ,balance]; ring

theorem coords_zero {S : K[X]} {d t : K} {M : Row K} (h : S.natDegree ≤ 6)
    (hc : ∀ i < 14, coords S d t M i = 0) : d = 0 ∧ S = 0 := by
  refine ⟨hc 7 (by decide),?_⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < 7
  · simpa only [coords,ite_eq_left hi] using hc i (by omega)
  exact coeff_eq_zero_of_natDegree_lt (by omega)

variable [CharP K 29]

theorem rep_pick (x : K) (i j : ℕ) :
    Rep x (pick i j : Elem c) (pick i j : K) := by
  unfold pick
  split <;> exact Rep.nat x _

theorem rep_combine {F : Row (Elem c)} (h : Sound c x) (hf : OnRow x F f) (n : ℕ) :
    Rep x (combine n F) (combine n f) := by
  induction n with
  | zero => exact Rep.nat _ 0
  | succ n ih => exact ih.add (hf n) h

end J2.Fourteen392.Place
