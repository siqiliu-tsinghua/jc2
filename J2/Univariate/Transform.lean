module

public import J2.Univariate.Cauchy

/-! # Changing the functional in a Cauchy numerator -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial

variable {K : Type*} [Field K] {μ ν : K[X] →ₗ[K] K} {D G : K[X]} {d : ℕ}

theorem numerator_zero (he : ∀ i < d, μ (X^i) = 0) (hg : G.natDegree ≤ d) :
    numerator μ G = 0 := by
  ext i
  rw [numerator_coeff _ _ (show G.natDegree ≤ i+d+1 by omega) he,
    coeff_eq_zero_of_natDegree_lt (by omega),zero_mul,coeff_zero]

def transform (D : K[X]) : (K[X] →ₗ[K] K) →ₗ[K] K[X] where
  toFun μ := numerator μ D
  map_add' μ ν := by
    have hh (j : ℕ) : partialNumerator (μ+ν) j = partialNumerator μ j + partialNumerator ν j := by
      induction j with
      | zero => simp [partialNumerator]
      | succ j ih =>
        rw [partialNumerator,partialNumerator,partialNumerator,ih,LinearMap.add_apply,map_add]
        ring
    induction D using Polynomial.induction_on' with
    | add P Q hp hq => rw [map_add,hp,hq,map_add,map_add]; ring
    | monomial j a => simp only [numerator,functional_monomial,hh,smul_add]
  map_smul' a μ := by
    have hh (j : ℕ) : partialNumerator (a • μ) j = a • partialNumerator μ j := by
      induction j with
      | zero => simp [partialNumerator]
      | succ j ih =>
        rw [partialNumerator,partialNumerator,ih,LinearMap.smul_apply,smul_eq_mul,map_mul,
          smul_eq_C_mul,smul_eq_C_mul]
        ring
    change numerator (a • μ) D = a • numerator μ D
    induction D using Polynomial.induction_on' with
    | add P Q hp hq => rw [map_add,hp,hq,map_add,smul_add]
    | monomial j c => simp only [numerator,functional_monomial,hh]; exact smul_comm ..

def twist (μ : K[X] →ₗ[K] K) (G : K[X]) := μ.comp (LinearMap.mul K K[X] G)

@[simp] theorem twist_apply (μ : K[X] →ₗ[K] K) (G H : K[X]) :
    twist μ G H = μ (G*H) := rfl

theorem transform_extend (he : ∀ H, μ (D*H) = 0) (G : K[X]) :
    transform (G*D) μ = G*transform D μ := by
  have hz : μ.comp (LinearMap.mul K K[X] D) = 0 := by
    apply LinearMap.ext
    exact he
  change numerator μ (G*D) = G*numerator μ D
  rw [numerator_mul,hz,show numerator 0 G = 0 from map_zero (transform G),add_zero]

theorem transform_twist (he : ∀ H, μ (D*H) = 0) (hg : numerator μ G = 0) :
    transform D (twist μ G) = G*transform D μ := by
  have ht := transform_extend he G
  change numerator μ (G*D) = _ at ht
  rw [mul_comm G,numerator_mul,hg,mul_zero,zero_add] at ht
  exact ht

end J2.Moment
