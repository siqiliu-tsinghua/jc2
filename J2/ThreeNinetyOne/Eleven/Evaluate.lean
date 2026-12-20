module

public import J2.ThreeNinetyOne.Eleven.Quartic

/-! # Evaluating a quadratic inverse over any algebra with invertible denominator -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open MvPolynomial Residue Five357 TwoTen.Ten

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z : K} {r E : ℕ}

theorem cleared (h : Pull E δ P A) (p : Bound (dir 1 1) P (↑(2*E:ℕ))) :
    quad δ^E*A = ∑ m ∈ P.support, C (P.coeff m) *
      (x K^(m 0)*y K^(m 1)*quad δ^(2*E-(m 0+m 1))) := by
  apply line_injective
  rw [map_mul,map_pow,line_quad,mul_pow,← pow_mul,mul_assoc,h,map_sum]
  conv_lhs => rw [invert,P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have ht := p _ hm
  rw [wt_dir] at ht
  have hu : m 0+m 1 ≤ 2*E := by omega
  simp only [reindex_term,wt_dir,Nat.cast_one,mul_one,show (↑(2*E:ℕ)-((m 0:ℤ)+m 1)).toNat =
    2*E-(m 0+m 1) by omega,map_mul,map_pow,push,subst_x,subst_y,subst_C,line_quad,
    show line K (x K) = x K from subst_x _ _,
    show line K (y K) = x K*y K from subst_y _ _,
    show ∀ a : K, line K (C a) = C a from fun a => subst_C _ _ _]
  rw [show x K^(2*E) = x K^(m 0+m 1)*x K^(2*E-(m 0+m 1)) by
    rw [← pow_add,Nat.add_sub_of_le hu]]
  simp only [mul_pow,pow_add]
  ring

theorem evaluate {S : Type*} [CommRing S] [Algebra K S]
    (h : Pull E δ P A) (p : Bound (dir 1 1) P (↑(2*E:ℕ)))
    (e w : Plane K →ₐ[K] S) {q : S} (hq : e (quad δ) = q) (hn : IsUnit q)
    (hx : e (x K) = q*w (x K)) (hy : e (y K) = q*w (y K)) :
    e A = q^E*w P := by
  apply (hn.pow E).mul_right_inj.mp
  rw [← hq,← map_pow,← map_mul,cleared h p,map_sum]
  conv_rhs => rw [P.as_sum,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have ht := p _ hm
  rw [wt_dir] at ht
  simp only [map_mul,map_pow,hq,hx,hy,monomial_pair,show ∀ c : K,
      e (C c) = w (C c) from fun c => (e.commutes c).trans (w.commutes c).symm,mul_pow]
  have hs : q^(m 0)*q^(m 1)*q^(2*E-(m 0+m 1)) = q^E*q^E := by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (by omega),← pow_add,two_mul]
  linear_combination w (C (P.coeff m))*w (x K)^m 0*w (y K)^m 1*hs

open Polynomial hiding C X in
theorem pull_border [Infinite K] (h : Pull (6*r) δ P A) (p : Box P (6*r) r δ)
    (ht : border P = (Polynomial.X^11*(Polynomial.X+Polynomial.C β))^r) :
    border A = (1+Polynomial.C β*Polynomial.X)^r := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:K)).infinite_compl.mono
  intro u hu
  change u ≠ 0 at hu
  let e := (Polynomial.aeval u).comp (border (K:=K))
  let w := (Polynomial.aeval u⁻¹).comp (border (K:=K))
  have he := evaluate h p.degree e w (q:=u^2) (by simp [e,quad,pow_two])
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hu)) (by simp [e,w])
    (by simp [e,w,pow_two,hu])
  change (border A).eval u = _
  change (border A).eval u = (u^2)^(6*r)*(border P).eval u⁻¹ at he
  rw [he,ht]
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_one]
  rw [pow_mul,← mul_pow]
  congr 1
  field_simp

end J2.ThreeNinetyOne.Eleven
