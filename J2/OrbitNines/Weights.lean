module

public import J2.OrbitNines.Read
public import J2.Minors.Weights

/-! # Six polynomial weights separating the first two terms at each position -/

@[expose] public section
noncomputable section
namespace J2.OrbitNines
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H U V G D : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]}
    {m n i j l k r s d E : ℕ}
open scoped Classical

abbrev Slot := Fin 3 × Fin 2

def step (r : Slot) := 15+3*r.2.val

def power (r : Slot) (j : Fin 3) : ℕ := if j = r.1 then r.2.val else 2

def weight (p : Fin 3 → K) (r : Slot) : K[X] :=
  ∏ j, (X-C (p j))^power r j

variable {p : Fin 3 → K}

theorem degree (p : Fin 3 → K) (r : Slot) : (weight p r).natDegree ≤ 5 := by
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  exact (by decide : ∀ r : Slot, (∑ j, power r j) ≤ 5) r

theorem factor (hp : Function.Injective p) (r : Slot) (j : Fin 3) :
    ∃ F, weight p r = (X-C (p j))^power r j*F ∧ F.eval (p j) ≠ 0 := by
  refine ⟨_,(Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm,?_⟩
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [eval_pow,eval_sub,eval_X,eval_C]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hp.ne (Finset.mem_erase.mp hi).1.symm))

theorem product (hp : Function.Injective p) (r s : Slot) (j : Fin 3) :
    ∃ F, weight p r*weight p s = (X-C (p j))^(power r j+power s j)*F ∧
      F.eval (p j) ≠ 0 := by
  obtain ⟨A,ha,ha'⟩ := factor hp r j
  obtain ⟨B,hb,hb'⟩ := factor hp s j
  exact ⟨A*B,by rw [ha,hb,pow_add,mul_mul_mul_comm],by rw [eval_mul]; exact mul_ne_zero ha' hb'⟩

theorem limits (r s : Slot) (j : Fin 3) :
    power r j+power s j ≤ 4 ∧
    step r+step s ≤ 30+3*(power r j+power s j) ∧
    (j ≠ r.1 → step r+step s < 30+3*(power r j+power s j)) ∧
    (r ≠ s → ∀ i : ℕ, 2*i ≤ step r+step s → 2*i < 30+3*(power r j+power s j)) := by
  rcases r with ⟨r,u⟩
  rcases s with ⟨s,v⟩
  simp only [ne_eq,Prod.mk.injEq,power,step]
  split_ifs <;> refine ⟨by omega,by omega,by omega,?_⟩ <;> intro h i hi <;> omega

theorem top (r : Slot) :
    (power r r.1+power r r.1 = 0 ∨ power r r.1+power r r.1 = 2) ∧
    step r+step r = 30+3*(power r r.1+power r r.1) := by
  simp only [step,power,ite_true]
  omega

end J2.OrbitNines
