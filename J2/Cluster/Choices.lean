module

public import J2.Cluster.Grid

/-!
# A finite, inspectable list of true splits
-/

@[expose] public section
namespace J2.Cluster
open Opposite Sieve GD

structure Choice where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  zero : ℕ
  orders : List ℕ
  deriving Repr, DecidableEq

def atOrder (a b d e k t : ℕ) : List Choice :=
  let j := k-b*t
  if 0 < t ∧ e*j ≠ d then
    let count := (e*k/d-present j)/b
    ((partitions 1 1 count t t).filter (legal b d e k j)).map (fun l => ⟨a,b,d,e,j,l⟩)
  else []

def choices (r s D c k n : ℕ) : List Choice :=
  if n = 1 then [] else
    over k fun b =>
      if 0 < b then
        over (b*D/k) fun a =>
          let d := b*D-a*k
          let e := b*c-a
          if 0 < d ∧ 0 < a ∧ e < (r+s)*d ∧ d ∣ c*k-D ∧ ¬d ∣ e ∧ d ∣ e*n ∧ a.Coprime b then
            over (k/b) (atOrder a b d e k)
          else []
      else []

def Choice.index (w : Choice) := common w.d (w.zero :: w.orders)

def Choice.proceed (w : Choice) (A B : ℕ) (test : ℕ → ℕ → ℕ → Bool) : Bool :=
  let X := w.a+w.b*A
  let Y := w.b*B
  decide (B ∣ X*w.orders.sum) && (decide (w.e*w.zero < w.d) || test X Y w.zero) &&
    w.orders.all fun i =>
      someUpTo (w.orders.sum/i) (fun q => decide (0 < q ∧ B ∣ X*q)) &&
      (decide (w.e*i < w.d) || (decide (w.d < w.e*i) && test 0 (X.gcd Y) i))

def tree (r s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, D, c, n, A, B, k =>
    gridEnd r s D c A B k || (choices r s D c k n).any fun w =>
      w.proceed A B (tree r s fuel w.d w.e w.index)

def live (r s D c n A B k : ℕ) := (choices r s D c k n).filter fun w =>
  w.proceed A B (tree r s (k-1) w.d w.e w.index)

variable {r s D c k n a b d e j m : ℕ} {l : List ℕ}

theorem mem_choices (u : ChildStep r s D c k a b d e m) (hindex : d ∣ e*n)
    (ht : k = j + b*l.sum) (hj : j < k) (hr : e*j ≠ d)
    (hp : ∀ i ∈ l, 0 < i) (hs : l.Pairwise (· ≥ ·)) (hl : legal b d e k j l = true) :
    (⟨a,b,d,e,j,l⟩ : Choice) ∈ choices r s D c k n := by
  have hn : n ≠ 1 := by
    rintro rfl
    rw [mul_one] at hindex
    exact u.fractional hindex
  have hk : 0 < k := by omega
  have hw := u.weight
  have he := u.source
  rw [choices,ite_eq_right hn]
  refine mem_over u.denom ?_
  rw [ite_eq_left u.bp]
  refine mem_over ((Nat.le_div_iff_mul_le hk).mpr (show a*k ≤ b*D by omega)) ?_
  dsimp only
  rw [show b*D-a*k = d by omega,show b*c-a = e by omega,
    ite_eq_left ⟨u.dp,u.ap,u.early,u.step,u.fractional,hindex,u.coprime⟩]
  refine mem_over ((Nat.le_div_iff_mul_le u.bp).mpr
    (show l.sum*b ≤ k by rw [mul_comm]; omega)) ?_
  have hpos : 0 < l.sum := Nat.pos_of_mul_pos_left (show 0 < b*l.sum by omega)
  rw [atOrder,show k-b*l.sum = j by omega,ite_eq_left ⟨hpos,hr⟩]
  refine List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨mem_partitions hs rfl
    (fun i hi => ⟨hp _ hi,one_dvd _⟩)
    (fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) i hi) ?_,hl⟩,rfl⟩
  simp only [legal,decide_eq_true_eq] at hl
  have hh := hl.2.1
  rw [Nat.le_div_iff_mul_le u.bp,mul_comm]
  omega

end J2.Cluster
