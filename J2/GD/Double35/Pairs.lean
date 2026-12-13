module

public import J2.Poles.Forced

/-! # Two orbits of conjugate double roots -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial

variable {K : Type*} [Field K] {f S : Polynomial K} {x y : K} {n : ℕ}

def pair (x : K) := (X-C x)*(X-C (-x))
def base (x y : K) := X*(pair x*pair y)^2

theorem pair_monic (x : K) : (pair x).Monic := (monic_X_sub_C x).mul (monic_X_sub_C _)

theorem pair_degree (x : K) : (pair x).natDegree = 2 := by
  rw [pair,(monic_X_sub_C x).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem eval_pair (x y : K) : (pair x).eval y = y^2-x^2 := by
  simp only [pair,eval_mul,eval_sub,eval_X,eval_C]
  ring

theorem base_comm (x y : K) : base x y = base y x := by rw [base,base,mul_comm (pair x)]

theorem base_factor (x y : K) :
    ∃ g, base x y = (X-C x)^2*g ∧ (g : Polynomial K).eval x = 4*x^3*(x^2-y^2)^2 := by
  refine ⟨X*((X-C (-x))*pair y)^2,?_,?_⟩
  · rw [base,pair]
    ring
  rw [eval_mul,eval_X,eval_pow,eval_mul,eval_sub,eval_X,eval_C,eval_pair]
  ring

theorem pair_coprime (hn : x^2 ≠ y^2) : IsCoprime (pair x) (pair y) := by
  apply IsCoprime.mul_left
  · exact Residue.coprime_linear (by rw [eval_pair]; exact sub_ne_zero.mpr hn)
  exact Residue.coprime_linear (by rw [eval_pair,neg_sq]; exact sub_ne_zero.mpr hn)

variable [CharZero K]

theorem separated (hx : x ≠ 0) : x ≠ -x := by
  intro he
  exact hx (by linear_combination he/2)

theorem pair_power (hx : x ≠ 0) (hp : (X-C x)^n ∣ f)
    (hm : (X-C (-x))^n ∣ f) : pair x^n ∣ f := by
  rw [pair,mul_pow]
  exact (Residue.coprime_linear (z := x) (v := X-C (-x))
    (by rw [eval_sub,eval_X,eval_C]; exact sub_ne_zero.mpr (separated hx))).pow.mul_dvd hp hm

theorem pair_product (hx : x ≠ 0) (hy : y ≠ 0) (hn : x^2 ≠ y^2) (h₀ : f.IsRoot 0)
    (hp : ∀ z, z^2 = x^2 ∨ z^2 = y^2 → (X-C z)^n ∣ f) :
    X*(pair x*pair y)^n ∣ f := by
  have ht := Residue.coprime_linear (z := 0) (v := (pair x*pair y)^n) (by
    rw [eval_pow,eval_mul,eval_pair,eval_pair]
    simp [hx,hy])
  rw [map_zero,sub_zero] at ht
  apply ht.mul_dvd (by simpa using dvd_iff_isRoot.mpr h₀)
  rw [mul_pow]
  exact (pair_coprime hn).pow.mul_dvd
    (pair_power hx (hp x (Or.inl rfl)) (hp _ (Or.inl (neg_sq _))))
    (pair_power hy (hp y (Or.inr rfl)) (hp _ (Or.inr (neg_sq _))))

theorem factorization (hf : f.Monic) (hd : f.natDegree = 9)
    (hx : x ≠ 0) (hy : y ≠ 0) (hn : x^2 ≠ y^2) (h₀ : f.IsRoot 0)
    (hp : ∀ z, z^2 = x^2 ∨ z^2 = y^2 → f.rootMultiplicity z = 2) :
    f = base x y := by
  have hm := (pair_monic x).mul (pair_monic y)
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_X.mul (hm.pow 2)) hf
    (pair_product hx hy hn h₀ (by intro z hz; rw [← hp z hz]; exact pow_rootMultiplicity_dvd f z))
    (by rw [hd,base,monic_X.natDegree_mul (hm.pow 2),natDegree_pow,natDegree_X,
      (pair_monic x).natDegree_mul (pair_monic y),pair_degree,pair_degree])

end J2.GD.Double35
