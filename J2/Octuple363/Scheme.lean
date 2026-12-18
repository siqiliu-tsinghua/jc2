module

public import J2.Octuple363.Column

/-! # The finite system and its two gradings -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}

def Cut (n k m : ℕ) : Prop := k ≤ 5 ∧ m ≤ 6 ∧ m ≤ 4*k ∧ 4*k < m+3*n+3
instance (n k m : ℕ) : Decidable (Cut n k m) := by unfold Cut; infer_instance

def Cell (t k m : ℕ) : Prop :=
  if t = 0 then m ≤ 4*k ∧ 11*k ≤ 56+3*m else
  if t = 1 then m ≤ 4*k ∧ 11*k ≤ 88+3*m ∧ ¬ (k = 9 ∧ m = 4) else
  if t ≤ 10 then Cut 4 k m else
  if t ≤ 14 then Cut (t-10) k m else t = 15 ∧ k = 1 ∧ m = 3

instance (t k m : ℕ) : Decidable (Cell t k m) := by unfold Cell; infer_instance

theorem Cell.small (h : Cell t k m) (hm : m ≤ 6) : t ≤ 15 ∧ k ≤ 9 := by
  unfold Cell at h
  unfold Cut at h
  split_ifs at h <;> omega

abbrev Charts (K : Type*) := ℕ → Series K

def pair (t : ℕ) : ℕ × ℕ :=
  match t with
  | 2 => (0,0)
  | 3 => (2,0)
  | 4 => (3,3)
  | 5 => (4,3)
  | 6 => (4,4)
  | 7 => (1,1)
  | 8 => (7,7)
  | 9 => (8,7)
  | 10 => (8,8)
  | _ => (0,0)

def productRow (F G : Series K) := Fold.row F G (Fold.coeffs (fun _ _ _ _ => 1))

def Laws (T : Charts K) : Prop :=
  T 14 3 0 = 0 ∨ T 11 1 0 = 0 ∨
    (∀ n, 1 ≤ n → n ≤ 3 → T (10+n) (n+1) (n+3) = 0) ∧
    ∀ n, 1 ≤ n → n ≤ 4 →
      T (10+n) (n+1) (n+2) + T 15 1 3*T (10+n) n (n-1) = 0

structure Scheme (T : Charts K) : Prop where
  first : T 0 0 0 = 1
  second : T 1 0 0 = 1
  sparse : ∀ t k m, m ≤ 6 → T t k m ≠ 0 → Cell t k m
  jac : ∀ k m, m ≤ 6 → ¬ (k = 13 ∧ m = 0) → bracket (T 0) (T 1) k m = 0
  link : ∀ t, 2 ≤ t → t ≤ 10 → ∀ k m, Cut 4 k m →
    T t k m = productRow (T (pair t).1) (T (pair t).2) k m
  divide : ∀ n, 1 ≤ n → n ≤ 4 → ∀ k m, Cut n k m →
    T (6+n) k m = productRow (T (2+n)) (T (10+n)) k m
  laws : Laws T

def clip (n : ℕ) (F : Series K) : Series K := fun k m => if Cut n k m then F k m else 0

def Cone (F : Series K) : Prop := ∀ k m, F k m ≠ 0 → m ≤ 4*k

theorem read_cone (u : ℕ) (P : Plane K) : Cone (read u P) := by
  intro k m hn
  unfold read at hn
  split at hn <;> simp_all

def Same (n : ℕ) (F G : Series K) : Prop :=
  ∀ i j, (F i j ≠ 0 → j ≤ 4*i) ∧ (G i j ≠ 0 → j ≤ 4*i) ∧ (Cut n i j → F i j = G i j)

theorem Cone.same (h : Cone F) (n : ℕ) : Same n F F :=
  fun i j => ⟨h i j,h i j,fun _ => rfl⟩

theorem Cone.same_clip (h : Cone F) (hn : n ≤ d) : Same n (clip d F) F := by
  intro i j
  refine ⟨?_,h _ _,fun hi => ite_eq_left (by unfold Cut at *; omega)⟩
  intro he
  by_contra hh
  exact he (ite_eq_right (by unfold Cut; omega))

theorem product_clip {U V : Series K} (hF : Same n U F) (hG : Same n V G)
    (hc : Cut n k m) : productRow U V k m = productRow F G k m := by
  unfold productRow Fold.row
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hu,hf,he⟩ := hF i j
  obtain ⟨hv,hg,hr⟩ := hG (k-i) (m-j)
  by_cases h : j ≤ 4*i
  · by_cases g : m-j ≤ 4*(k-i)
    · simp only [Finset.mem_range] at hi hj
      rw [he (by unfold Cut at *; omega),hr (by unfold Cut at *; omega)]
    rw [not_ne_iff.mp (mt hv g),not_ne_iff.mp (mt hg g),mul_zero,mul_zero]
  rw [not_ne_iff.mp (mt hu h),not_ne_iff.mp (mt hf h),mul_zero,zero_mul,zero_mul]

end J2.Octuple363
