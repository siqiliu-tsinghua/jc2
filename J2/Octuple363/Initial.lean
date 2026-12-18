module

public import J2.Octuple363.Corner
public import J2.Octuple363.Tree

/-! # Lifting the first angular row and eliminating its residuals -/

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


def agrees (d : ℕ) (F : ℕ → Expr) (G qs : ℕ → Codes) :=
  (List.range 8).all fun i =>
    valid d (topLine F (fun j => term (G j)) (i+1)) (qs (i+1))

def collectRow (F : ℕ → Expr) : ℕ → List Codes → Terms
  | _,[] => .nil
  | i,c::cs => accumulate (F i) (term c) (collectRow F (i+1) cs)

def residual (c : ℕ) (G : ℕ → Codes) := topLine (topF c) (fun i => term (G i))

def obtained (d : ℕ) (G : ℕ → Codes) (s : Expr) (cs : List Codes) :=
  trees (Terms.collect s (collectRow (residual d G) 9 cs))

variable [CharP K 59] {F : ℕ → Expr} {G qs : ℕ → Codes} {d : ℕ} {cs : List Codes}

theorem get_angles (h : Scheme T) (hf : ∀ i, Holds σ (F i) (T 0 i 0)) (h₀ : G 0 = [(1,1)])
    (hd : root σ d = 0) (ht : agrees d F G qs = true) :
    ∀ i ≤ 8, T 1 i 0 = run σ (G i) := by
  apply recover h (by simp [h₀,run,value_one,root_one])
  intro k hk hk'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hq := List.all_eq_true.mp ht k (List.mem_range.mpr (by omega))
  exact verified hd (line_ok hf (fun i => term_ok σ (G i)) _) hq

theorem equations (h : Scheme T) (ha : T 0 1 0 = (n:K))
    (hg : ∀ i, 8 < i → G i = []) (h₀ : G 0 = [(1,1)])
    (ht : agrees 0 (topF n) G qs = true) :
    ∀ i ≤ 12, Holds (assign T) (residual n G i) 0 := by
  have hv (i : ℕ) : T 1 i 0 = run (assign T) (G i) := by
    rcases le_or_gt i 8 with hi|hi
    · exact get_angles h (top_ok h ha) h₀ (root_zero _) ht i hi
    rw [h.right _ hi,hg _ hi,run]
  intro i hi
  have he := line_ok (top_ok h ha) (g := fun j => T 1 j 0)
    (fun j => by rw [hv]; exact term_ok (assign T) (G j)) i
  have hr := h.jac i 0 (by decide) (by omega)
  simp only [bracket,Fold.row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at hr he
  rw [hr] at he
  exact he

omit [CharP K 59] in
theorem combination_ok (h : ∀ j ≤ 12, Holds σ (F j) 0) (hi : i+cs.length ≤ 13) :
    Rep σ (collectRow F i cs) 0 := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at hi
    have hh := accumulated (ih (i := i+1) (by omega)) (h i (by omega)) (term_ok σ c)
    rw [mul_zero,add_zero] at hh
    exact hh

theorem obtain_zero (he : ∀ i ≤ 12, Holds σ (residual n G i) 0)
    (hs : Holds σ A u) (hl : cs.length = 4) (ht : obtained n G A cs = true) : u = 0 := by
  exact trees_ok (inserted (combination_ok (i := 9) he (cs := cs) (by omega)) hs) ht

end Verify

end J2.Octuple363
