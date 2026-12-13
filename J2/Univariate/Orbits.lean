module

public import J2.Univariate.Change
public import Mathlib.Algebra.Polynomial.Expand

/-! # A polynomial of representatives for the nonzero rotation orbits -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f L : Polynomial K} {p e : ℕ} {z : K}

structure Orbits (f L : Polynomial K) (p e : ℕ) : Prop where
  pp : 0 < p
  nz : L.eval 0 ≠ 0
  split : f = X^e*expand K p L

namespace Orbits

theorem ne (h : Orbits f L p e) : L ≠ 0 := fun he => h.nz (by rw [he,eval_zero])

theorem full_ne (h : Orbits f L p e) : f ≠ 0 := by
  rw [h.split]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero h.pp).mpr h.ne)

theorem total (h : Orbits f L p e) : f.natDegree = e+p*L.natDegree := by
  have hn := (expand_ne_zero h.pp).mpr h.ne
  rw [h.split,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,natDegree_expand,
    Nat.mul_comm L.natDegree]

theorem order [CharZero K] (h : Orbits f L p e) (hz : z ≠ 0) :
    f.rootMultiplicity z = L.rootMultiplicity (z^p) := by
  have hn := (expand_ne_zero h.pp).mpr h.ne
  rw [h.split,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn),
    rootMultiplicity_eq_zero (by simp [hz]),zero_add,expand_eq_comp_X_pow,
    order_comp_pow h.ne hz h.pp]

theorem realize [CharZero K] [IsAlgClosed K] (h : Orbits f L p e) (a : K)
    (ha : a ≠ 0) : ∃ z : K, z ≠ 0 ∧ f.rootMultiplicity z = L.rootMultiplicity a := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a h.pp
  have hn : z ≠ 0 := by intro h₀; rw [h₀,zero_pow h.pp.ne'] at hz; exact ha hz.symm
  exact ⟨z,hn,by rw [h.order hn,hz]⟩

end Orbits

end J2
