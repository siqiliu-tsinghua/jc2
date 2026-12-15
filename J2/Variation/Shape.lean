module

public import J2.Variation.Degree

/-! # The five scalar parameters of the first three terminal variations -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}


variable {D B : Plane K}

variable [CharZero K]

theorem Data.support (h : Data P D B) (hi : i ≤ 3) (hn : (coeffX D i).coeff j ≠ 0) :
    j = i+1 ∨ (2 ≤ i ∧ j = i-2) := by
  have hh := (le_natDegree_of_ne_zero hn).trans (h.degree hi).1
  rw [coeffX_coeff,entry] at hn
  have hm := h.grid _ (MvPolynomial.mem_support_iff.mpr hn)
  simp only [idx_left,idx_right,Nat.cast_one,one_mul,Nat.cast_ofNat] at hm
  omega

structure Shape (D B : Plane K) (r a b c d : K) : Prop where
  d1 : coeffX D 1 = C (13*r) * X^2
  d2 : coeffX D 2 = C (12*a)*X^3+C b
  d3 : coeffX D 3 = C (11*c)*X^4+C (11*d)*X
  b1 : coeffX B 1 = C (-2*r)*X
  b2 : coeffX B 2 = C (-3*a)*X^2
  b3 : coeffX B 3 = C (-4*c)*X^3-C d

theorem Data.shape (h : Data P D B) :
    ∃ r a b c d, Shape D B r a b c d := by
  let r := (coeffX D 1).coeff 2/13
  let a := (coeffX D 2).coeff 3/12
  let b := (coeffX D 2).coeff 0
  let c := (coeffX D 3).coeff 4/11
  let d := (coeffX D 3).coeff 1/11
  have hd1 : coeffX D 1 = C (13*r)*X^2 := by
    ext j
    rw [coeff_C_mul_X_pow]
    split_ifs with he
    · subst j; unfold r; ring
    by_contra hn
    have := h.support (by decide : 1 ≤ 3) hn
    omega
  have hd2 : coeffX D 2 = C (12*a)*X^3+C b := by
    ext j
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C]
    by_cases hj : j = 0
    · subst j; simp [b]
    by_cases hk : j = 3
    · subst j; norm_num [a]; ring
    simp [hj,hk]
    by_contra hn
    have := h.support (by decide : 2 ≤ 3) hn
    omega
  have hd3 : coeffX D 3 = C (11*c)*X^4+C (11*d)*X := by
    ext j
    rw [coeff_add,coeff_C_mul_X_pow,← pow_one (X : K[X]),coeff_C_mul_X_pow]
    by_cases hj : j = 1
    · subst j; norm_num [d]; ring
    by_cases hk : j = 4
    · subst j; norm_num [c]; ring
    simp [hj,hk]
    by_contra hn
    have := h.support (by decide : 3 ≤ 3) hn
    omega
  refine ⟨r,a,b,c,d,hd1,hd2,hd3,?_,?_,?_⟩
  · have he := h.divergence (by decide : 1 ≤ 14)
    rw [hd1] at he
    norm_num [derivative_mul,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (show (13:K[X]) ≠ 0 by norm_num)
    linear_combination he
  · have he := h.divergence (by decide : 2 ≤ 14)
    rw [hd2] at he
    norm_num [derivative_mul,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (show (12:K[X]) ≠ 0 by norm_num)
    linear_combination he
  · have he := h.divergence (by decide : 3 ≤ 14)
    rw [hd3] at he
    norm_num [derivative_mul,map_ofNat] at he ⊢
    apply mul_left_cancel₀ (show (11:K[X]) ≠ 0 by norm_num)
    linear_combination he

end J2.Variation
