module

public import J2.SevenReturn.Slots
public import J2.Check.Triple

/-! # Exact trilinear equations for the quartic and both remainders -/

@[expose] public section
noncomputable section
namespace J2.SevenReturn
open Check TwinTwelve

variable {K : Type*} [Field K] {P Q S T V U R W : Plane K} {J L N a b c d t : K}
    {m n e k i j : ℕ} {f g : Polynomial K}

def equation (i j : ℕ) : Check.Sum :=
  add (times (1,2) (triple (table 1) (table 1) (table 3) (i+1) (j+1)))
    (add (times (1,-3) (triple (table 2) (table 1) (table 2) (i+1) (j+1)))
      (add (pair (table 2) (table 3) (i+1) (j+1)) (times (1,2) (Finite.rhsCode i j))))

theorem Quartic.equation_ok (h : Quartic V R U J L N a b c) (i j : ℕ) :
    eval (assignment V R U J L N a b c) (equation i j) = 0 := by
  let σ := assignment V R U J L N a b c
  have hv : Represents σ (table 1) V := h.represents (.inl rfl)
  have hr : Represents σ (table 2) R := h.represents (.inr (.inl rfl))
  have hu : Represents σ (table 3) U := h.represents (.inr (.inr rfl))
  have ha : Finite.Values σ J L N a b c := by
    constructor <;> simp (disch := decide) only [σ,at_input] <;> rfl
  change eval σ _ = _
  simp only [equation,eval_add,eval_times,triple_ok hv hv hu,triple_ok hr hv hr,
    pair_ok hr hu,ha.source,value_one,Int.cast_ofNat,Int.cast_neg]
  have he : MvPolynomial.C (2:K)*(V*(x K*y K*jac V U)) -
      MvPolynomial.C (3:K)*(R*(x K*y K*jac V R))+x K*y K*jac R U =
      MvPolynomial.C (2:K)*(x K*y K*rhs J L N a b c) := by
    rw [map_ofNat,map_ofNat]
    linear_combination x K*y K*h.eqn
  have hh := congrArg (fun P => entry P (i+1) (j+1)) he
  simp only [entry_add,entry_sub,entry_scale] at hh
  linear_combination -hh

structure Data (σ : ℕ → K) : Prop where
  rows : ∀ i j, eval σ (equation i j) = 0
  nn : value σ (label 0) ≠ 0
  bn : value σ (label 2) ≠ 0

theorem Quartic.data (h : Quartic V R U J L N a b c) :
    Data (assignment V R U J L N a b c) := by
  refine ⟨h.equation_ok,?_,?_⟩
  · rw [at_input _ _ _ _ _ _ _ _ _ (by decide)]; exact h.nn
  rw [at_input _ _ _ _ _ _ _ _ _ (by decide)]; exact h.bn

structure Flat (σ : ℕ → K) : Prop extends Data σ where
  vanish : value σ (tag 2 0 3) = 0

structure Cubic (σ : ℕ → K) : Prop extends Data σ where
  active : value σ (tag 2 0 3) ≠ 0

variable {σ : ℕ → K}

theorem Flat.base (h : Flat σ) : eval σ (form (tag 2 0 3,1,[])) = 0 := by
  simp [eval_form,eval,h.vanish]

theorem Cubic.active_power (h : Cubic σ) (n : ℕ) :
    value σ ((tag 2 0 3)^n) ≠ 0 := by
  rw [value_pow]
  exact pow_ne_zero n h.active

theorem Cubic.combined (h : Cubic σ) :
    eval σ (add (equation 3 5) (equation 7 4)) = 0 := by
  rw [eval_add,h.rows,h.rows,zero_add]

end J2.SevenReturn
