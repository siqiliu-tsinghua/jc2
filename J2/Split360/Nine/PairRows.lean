module

public import J2.Split360.Nine.Sides

/-! # The common two-point divisor -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem pair_divide (hb : b ≠ 0) (h₀ : (X-C (0:K))^k ∣ p) (h₁ : (X-C b)^k ∣ p) :
    pair b^k ∣ p := by
  have hc : IsCoprime (X-C 0) (X-C b) := coprime_linear (by simp [hb])
  simpa [pair,mul_pow] using hc.pow.mul_dvd h₀ h₁

theorem pair_short (hd : p.natDegree ≤ i) (hp : pair b^k ∣ p) :
    ∃ f : K[X], p=pair b^k*f ∧ f.natDegree ≤ i-2*k := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨f,hf,?_⟩
  by_cases hh : f=0
  · simp [hh]
  rw [hf,natDegree_mul (pow_ne_zero _ (pair_ne b)) hh,natDegree_pow,pair_deg] at hd
  omega

theorem pair_constant (hd : p.natDegree ≤ 2*k) (hp : pair b^k ∣ p) :
    ∃ c : K, p=pair b^k*C c := by
  obtain ⟨f,hf,hh⟩ := pair_short hd hp
  exact ⟨f.coeff 0,hf.trans (congrArg _ (eq_C_of_natDegree_eq_zero (by omega)))⟩

theorem pair_balance (hd : p.natDegree ≤ i) (hp : pair b^k ∣ p) (hi : i ≤ 2*k) :
    Balanced b i p := by
  rcases hi.eq_or_lt with h|h
  · subst i
    obtain ⟨c,hc⟩ := pair_constant hd hp
    rw [hc,show 2*k=2*k+0 by omega]
    exact ((Balanced.span b).times k).mul (Balanced.Cst b c)
  have he : p=0 := by
    by_contra hn
    have hx := (natDegree_le_of_dvd hp hn).trans hd
    rw [natDegree_pow,pair_deg] at hx
    omega
  rw [he];exact Balanced.zero ..

theorem pair_lead (hp : p=pair b^k*f) (hz : z=0 ∨ z=b) :
    (p.comp (X+C z)).coeff k=(2*z-b)^k*f.eval z := by
  have he : (pair b).comp (X+C z)=X*(X+C (2*z-b)) := by
    rw [pair,mul_comp,sub_comp,X_comp,C_comp]
    rcases hz with rfl|rfl <;> simp [map_ofNat] <;> ring
  rw [hp,mul_comp,pow_comp,he,mul_pow,mul_assoc,coeff_X_pow_mul',
    ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,eval_pow,
    eval_add,eval_X,eval_C,zero_add,eval_comp,eval_add,eval_X,eval_C,zero_add]

theorem Sides.sixth (h : Sides G U V b u v a c) (hi : i ≤ 12) :
    pair b^(i/2) ∣ term 6 36 G i :=
  pair_divide h.nz (h.left.sixth i hi) (h.right.sixth i hi)

theorem Sides.cube (h : Sides G U V b u v a c) (hi : 13 ≤ i) (hn : i ≤ 17) :
    pair b^((i+1)/2) ∣ term 3 36 G i :=
  pair_divide h.nz (h.left.cube i hi hn) (h.right.cube i hi hn)

theorem Sides.last (h : Sides G U V b u v a c) (hi : 13 ≤ i) (hn : i < 18) :
    Balanced b i (term 3 36 G i) :=
  pair_balance (term_degree h.degree 3 i) (h.cube hi (by omega)) (by omega)

end J2.Split360.Nine
