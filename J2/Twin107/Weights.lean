module

public import J2.Minors.Weights

/-! # Three polynomial tests at each of two distinct roots -/

@[expose] public section
noncomputable section
namespace J2.Twin107
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R H : Plane K} {z b v J u : K}
    {f g A B F W : K[X]} {i j m k l : ℕ} {p : Fin 2 → K}

abbrev Slot := Fin 3 × Fin 2

def step (r : Slot) := 5+r.1.val

def power (r : Slot) (j : Fin 2) : ℕ := if j = r.2 then r.1.val else 3

def weight (p : Fin 2 → K) (r : Slot) : K[X] :=
  ∏ j, (X-C (p j))^power r j

theorem degree (p : Fin 2 → K) (r : Slot) : (weight p r).natDegree ≤ 5 := by
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact (by decide : ∀ r : Slot, (∑ j, power r j) ≤ 5) r

theorem product (p : Fin 2 → K) (r s : Slot) (j : Fin 2) :
    (X-C (p j))^(power r j+power s j) ∣ weight p r*weight p s := by
  rw [pow_add]
  exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

def rest (p : Fin 2 → K) (j : Fin 2) : K[X] :=
  ∏ i ∈ Finset.univ.erase j, (X-C (p i))^3

theorem factor (r : Slot) : weight p r = (X-C (p r.2))^r.1.val * rest p r.2 := by
  rw [weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ r.2),show power r r.2 = r.1.val by simp [power]]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [power,ite_eq_right (Finset.mem_erase.mp hj).1]

theorem unit (hp : Function.Injective p) (j : Fin 2) : ((rest p j)^2).eval (p j) ≠ 0 := by
  rw [eval_pow,rest,eval_prod]
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hp.ne (Finset.mem_erase.mp hi).1.symm))

theorem limits (r s : Slot) (j : Fin 2) :
    power r j+power s j ≤ 6 ∧ step r+step s ≤ 10+(power r j+power s j) ∧
    (j ≠ r.2 ∨ r.2 ≠ s.2 → step r+step s < 10+(power r j+power s j)) := by
  simp only [power,step]
  split_ifs <;> omega

end J2.Twin107
