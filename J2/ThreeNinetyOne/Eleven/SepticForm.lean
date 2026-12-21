module

public import J2.ThreeNinetyOne.Eleven.SepticRise
public import J2.ThreeNinetyOne.Eleven.SepticJointData

/-! # Encoding the two columns and six joint rows with three weights -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Check.LinearMod
namespace Slice

variable {x w : ℕ → K}

def obsAt (x : ℕ → K) := action 14 (packed values) x

def left (x : ℕ → K) (a b : K) (i : ℕ) :=
  a*(6*obsAt x (31+i))-b*obsAt x i

def right (x : ℕ → K) (c d : K) (i : ℕ) :=
  c*(2*obsAt x (47+i))-d*obsAt x (16+i)

structure Relations (x : ℕ → K) (a b c d u v : K) : Prop where
  two : ∀ i < 10, Joint.strip (left x a b) i = 0
  three : ∀ i < 9, Joint.strip (right x c d) i = 0
  six : ∀ i < 6, v*Joint.strip (right x c d) (9+i)+2*i*(u*Joint.strip (left x a b) (10+i)) = 0

def Extra (x : ℕ → K) (a b c d : K) : Prop :=
  left x a b 2 = 0 ∧ right x c d 1 = 0 ∧ right x c d 2 = 0

/-- Tags 1, 2 and 3 refer to the three weights. Tag 0 denotes zero. -/
structure Tags where
  extra : Bool
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ

def term (s i : ℕ) : Table :=
  fun t j => if t+1 = s then packed values i j else 0

def leftTable (a b i : ℕ) : Table :=
  (6:ℕ) • term a (31+i) - term b i

def rightTable (c d i : ℕ) : Table :=
  (2:ℕ) • term c (47+i) - term d (16+i)

def trimmed (t : ℕ → Table) (i : ℕ) : Table :=
  t i - (if i < 3 then t i else if 7 ≤ i ∧ i < 10 then (6:ℕ) • t (i-7)
    else if 14 ≤ i ∧ i < 17 then t (i-14) else 0)

def equation (z : Tags) (i : ℕ) : Table :=
  if i < 10 then
    if z.extra = true ∧ i = 2 then leftTable z.a z.b i
    else trimmed (leftTable z.a z.b) i
  else if i < 19 then
    if z.extra = true ∧ (i-10 = 1 ∨ i-10 = 2) then rightTable z.c z.d (i-10)
    else trimmed (rightTable z.c z.d) (i-10)
  else trimmed (rightTable z.g z.h) (9+(i-19)) +
    (2*(i-19):ℕ) • trimmed (leftTable z.e z.f) (10+(i-19))

def system (z : Tags) (t i j : ℕ) : ℤ := equation z i t j

def evalRows (w x : ℕ → K) : Table →+ K where
  toFun M := ∑ t ∈ Finset.range 3, w t * ∑ j ∈ Finset.range 14, (M t j:K)*x j
  map_zero' := by simp
  map_add' := by
    intro M N
    simp only [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,mul_add]

def pick (w : ℕ → K) (s : ℕ) : K :=
  if s = 1 then w 0 else if s = 2 then w 1 else if s = 3 then w 2 else 0

theorem evalTerm (s i : ℕ) : evalRows w x (term s i) = pick w s * obsAt x i := by
  change (∑ t ∈ Finset.range 3, w t * ∑ j ∈ Finset.range 14, ((term s i t j:ℤ):K)*x j) = _
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [term,zero_add]
  by_cases h₁ : s = 1
  · subst s
    norm_num [pick,obsAt,action]
  by_cases h₂ : s = 2
  · subst s
    norm_num [pick,obsAt,action]
  by_cases h₃ : s = 3
  · subst s
    norm_num [pick,obsAt,action]
  simp [pick,h₁,h₂,h₃,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]

theorem evalLeft (a b i : ℕ) :
    evalRows w x (leftTable a b i) = left x (pick w a) (pick w b) i := by
  rw [leftTable,map_sub,map_nsmul,evalTerm,evalTerm,nsmul_eq_mul,left]
  push_cast
  ring

theorem evalRight (c d i : ℕ) :
    evalRows w x (rightTable c d i) = right x (pick w c) (pick w d) i := by
  rw [rightTable,map_sub,map_nsmul,evalTerm,evalTerm,nsmul_eq_mul,right]
  push_cast
  ring

theorem evalTrim (t : ℕ → Table) (i : ℕ) :
    evalRows w x (trimmed t i) = Joint.strip (fun j => evalRows w x (t j)) i := by
  unfold trimmed Joint.strip Joint.spread
  rw [map_sub]
  split_ifs <;> first | rfl | rw [map_nsmul,nsmul_eq_mul,Nat.cast_ofNat] | simp

theorem strip_mul (r : ℕ → K) (u : K) (i : ℕ) :
    Joint.strip (fun j => u*r j) i = u * Joint.strip r i := by
  unfold Joint.strip Joint.spread
  split_ifs <;> ring

theorem satisfies {z : Tags} (hr : Relations x (pick w z.a) (pick w z.b)
    (pick w z.c) (pick w z.d) u v)
    (ht : z.extra = true → Extra x (pick w z.a) (pick w z.b) (pick w z.c) (pick w z.d))
    (he : pick w z.e = u*pick w z.a) (hf : pick w z.f = u*pick w z.b)
    (hg : pick w z.g = v*pick w z.c) (hh : pick w z.h = v*pick w z.d) :
    Rise.Satisfies 14 25 (system z) w x := by
  intro i hi
  change evalRows w x (equation z i) = 0
  unfold equation
  split
  · split
    · rename_i h
      rw [evalLeft,h.2]
      exact (ht h.1).1
    rw [evalTrim]
    simp only [evalLeft]
    exact hr.two i (by omega)
  split
  · split
    · rename_i h
      rw [evalRight]
      rcases h.2 with h'|h'
      · rw [h']
        exact (ht h.1).2.1
      rw [h']
      exact (ht h.1).2.2
    rw [evalTrim]
    simp only [evalRight]
    exact hr.three _ (by omega)
  rw [map_add,map_nsmul,evalTrim,evalTrim,nsmul_eq_mul]
  have h₂ : left x (pick w z.e) (pick w z.f) =
      fun j => u*left x (pick w z.a) (pick w z.b) j := by
    funext j
    rw [left,left,he,hf]
    ring
  have h₃ : right x (pick w z.g) (pick w z.h) =
      fun j => v*right x (pick w z.c) (pick w z.d) j := by
    funext j
    rw [right,right,hg,hh]
    ring
  simp only [evalLeft,evalRight,h₂,h₃,strip_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact hr.six (i-19) (by omega)

end Slice

end Septic

end J2.ThreeNinetyOne.Eleven
