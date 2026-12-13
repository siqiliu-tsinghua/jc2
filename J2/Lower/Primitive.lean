module

public import J2.Calculus
public import J2.Degree

/-!
# A polynomial potential for a Keller pair

The form Q dP + c X dY is closed when [P,Q] = c. Integrating it
in the polynomial ring produces a second bracket with source X P_X.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}

theorem partial_surjective (i : Fin 2) (P : Plane K) : ∃ U : Plane K, pderiv i U = P := by
  let f (d : Exponent) := monomial (d+Finsupp.single i 1)
    (P.coeff d/((d i:K)+1))
  refine ⟨∑ d ∈ P.support, f d,?_⟩
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold f
  have hn : (d i:K)+1 ≠ 0 := by exact_mod_cast (show d i+1 ≠ 0 by omega)
  rw [pderiv_monomial,add_tsub_cancel_right,Finsupp.add_apply,Finsupp.single_eq_same,
    Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ hn]

theorem polynomial_primitive (h : pderiv 1 P = pderiv 0 Q) :
    ∃ G : Plane K, pderiv 0 G = P ∧ pderiv 1 G = Q := by
  obtain ⟨A,hA⟩ := partial_surjective 0 P
  obtain ⟨B,hB⟩ := partial_surjective 1 (Q-pderiv 1 A)
  have hv : pderiv 0 (Q-pderiv 1 A) = 0 := by
    rw [map_sub,pderiv_comm 0 1,hA,h,sub_self]
  refine ⟨A+subst 0 (y K) B,?_,?_⟩
  · rw [map_add,hA,pderiv_subst]
    simp [y]
  · rw [map_add,pderiv_subst,hB,subst_of_pderiv_zero_zero hv]
    simp [y]

theorem Keller.potential (h : Keller P Q) : ∃ G : Plane K, jac P G = x K * pderiv 0 P := by
  obtain ⟨c,hn,he⟩ := h
  have ht : pderiv 1 (Q*pderiv 0 P) = pderiv 0 (C c*x K+Q*pderiv 1 P) := by
    rw [pderiv_mul,map_add,pderiv_C_mul,show pderiv 0 (x K) = 1 by simp [x],
      pderiv_mul,pderiv_comm 0 1,mul_one,← he,jac]
    ring
  obtain ⟨G,hg,hg'⟩ := polynomial_primitive ht
  refine ⟨C c⁻¹*G,?_⟩
  rw [jac_C_mul_right,jac,hg,hg',show pderiv 0 P*(C c*x K+Q*pderiv 1 P) -
    pderiv 1 P*(Q*pderiv 0 P) = C c*(x K*pderiv 0 P) by ring,
    ← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

end J2
