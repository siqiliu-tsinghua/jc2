module

public import J2.Fourteen392.Chart

/-! # 消去齐次系统的前八个坐标 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

abbrev num [NatCast R] (n : ℕ) : R := ↑n
abbrev Row (R : Type*) := ℕ → R
abbrev Table (R : Type*) := ℕ → Row R

def dot (n : ℕ) (r v : Row K) := ∑ j ∈ Finset.range n, r j * v j

def lower [Sub R] [Mul R] (M : Table R) (i j : ℕ) :=
  M 0 0 * M (i+1) (j+1) - M (i+1) 0 * M 0 (j+1)

/-- 同时返回主元的积和最后一行。 -/
def solve [Sub R] [Mul R] [NatCast R] : ℕ → Table R → R × Row R
  | 0, M => (num 1,M 0)
  | n+1, M =>
    let r := solve n (lower M)
    (M 0 0*r.1,r.2)

variable {n d : ℕ} {M : Table K} {v : Row K}

theorem dot_step (r v : Row K) (n : ℕ) :
    dot (n+1) r v = r 0*v 0 + dot n (fun j => r (j+1)) (fun j => v (j+1)) := by
  rw [dot,Finset.sum_range_succ',add_comm]
  rfl

theorem dot_lower (h : ∀ i ≤ n+1, dot (n+d+1) (M i) v = 0) (i) (hi : i ≤ n) :
    dot (n+d) (lower M i) (fun j => v (j+1)) = 0 := by
  have h₀ := h 0 (by omega)
  have h₁ := h (i+1) (by omega)
  rw [dot_step] at h₀ h₁
  simp only [dot,lower,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] at *
  linear_combination M 0 0*h₁ - M (i+1) 0*h₀

theorem solve_ok (h : ∀ i ≤ n, dot (n+d) (M i) v = 0) (hp : (solve n M).1 ≠ 0) :
    dot d (solve n M).2 (fun j => v (n+j)) = 0 ∧
      ((∀ j < d, v (n+j) = 0) → ∀ j < n+d, v j = 0) := by
  induction n generalizing M v with
  | zero =>
    simp only [zero_add,solve] at *
    exact ⟨h 0 le_rfl,id⟩
  | succ n ih =>
    rw [solve] at hp
    obtain ⟨hp₀,hp₁⟩ := mul_ne_zero_iff.mp hp
    rw [Nat.succ_add] at h
    obtain ⟨hf,hs⟩ := ih (M := lower M) (v := fun j => v (j+1)) (dot_lower h) hp₁
    simp only [solve,Nat.succ_add]
    refine ⟨hf,fun hz => ?_⟩
    have ht := hs hz
    intro j hj
    cases j with
    | succ j => exact ht j (by omega)
    | zero =>
      have hh := h 0 (by omega)
      have he : dot (n+d) (fun j => M 0 (j+1)) (fun j => v (j+1)) = 0 :=
        Finset.sum_eq_zero fun j hj => mul_eq_zero_of_right _ (ht j (Finset.mem_range.mp hj))
      rw [dot_step,he,add_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hp₀

/-- 对保持常数一、乘法和消元步骤的关系作归纳，使内核核验递推时无需展开商中的字运算。 -/
private theorem solve_rel [Sub R] [Mul R] [NatCast R] (rel : R → K → Prop)
    (one : rel (num 1) (num 1))
    (mul : ∀ {u v a b}, rel u a → rel v b → rel (u*v) (a*b))
    (step : ∀ {V : Table R} {N : Table K}, (∀ i j, rel (V i j) (N i j)) →
      ∀ i j, rel (lower V i j) (lower N i j))
    {V : Table R} (hv : ∀ i j, rel (V i j) (M i j)) (n : ℕ) :
    rel (solve n V).1 (solve n M).1 ∧ ∀ j, rel ((solve n V).2 j) ((solve n M).2 j) := by
  induction n generalizing V M with
  | zero => exact ⟨one, hv 0⟩
  | succ n ih =>
    have hs := ih (step hv)
    exact ⟨mul (hv 0 0) hs.1, hs.2⟩

def OnRow (x : K) (u : Row (Elem c)) (v : Row K) := ∀ i, Rep x (u i) (v i)
def OnTable (x : K) (U : Table (Elem c)) (M : Table K) := ∀ i, OnRow x (U i) (M i)

variable [CharP K 29] {U : Table (Elem c)}

theorem OnTable.lower_ok (hu : OnTable x U M) (h : Sound c x) :
    OnTable x (lower U) (lower M) :=
  fun i j => ((hu 0 0).mul (hu (i+1) (j+1)) h).sub ((hu (i+1) 0).mul (hu 0 (j+1)) h) h

theorem OnTable.solve (hu : OnTable x U M) (h : Sound c x) (n : ℕ) :
    Rep x (solve n U).1 (solve n M).1 ∧ OnRow x (solve n U).2 (solve n M).2 :=
  solve_rel (Rep (c := c) x) (Rep.nat x 1) (fun ha hb => ha.mul hb h)
    (fun hv => OnTable.lower_ok hv h) hu n

end J2.Fourteen392.Place
