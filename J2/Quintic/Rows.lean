module

public import J2.Quintic.Bracket

/-! # The odd rows after the shift, computed in the polynomial ring -/

@[expose] public section
noncomputable section
namespace J2.Quintic
open MvPolynomial

variable {K : Type*} [Field K] {P Q T : Plane K} {A H L q : Polynomial K} {J : K}

theorem lhs_eq (H : Polynomial K) (T : Plane K) :
    bracket 6 30 (quadratic H) T =
      x K^1*vertical (2*Polynomial.X)*pderiv 1 T -
      x K^1*vertical 60*T +
      (x K^0*vertical (flow 6 H) + x K^2*vertical 6)*pderiv 0 T := by
  norm_num [bracket,quadratic,jac,vertical_dx,vertical_dy,flow,GD.radial,map_ofNat,x,y]
  ring

theorem rhs_eq (J : K) (A L : Polynomial K) :
    rhs J A L =
      x K^2*vertical (Polynomial.C J*Polynomial.X^19) -
      x K^1*vertical (2*Polynomial.C J*Polynomial.X^19*A) +
      x K^0*vertical (Polynomial.C J*Polynomial.X^19*(A^2-Polynomial.X^12*L)) := by
  norm_num [rhs,map_ofNat]
  ring

theorem coeffX_term_mul (p : Polynomial K) (n i : ℕ) (T : Plane K) :
    coeffX (x K^n*vertical p*T) i =
      ∑ j ∈ Finset.range (i+1), (if j = n then p else 0) * coeffX T (i-j) := by
  rw [coeffX_mul]
  simp only [coeffX_x_vertical]

open Polynomial

set_option maxHeartbeats 600000 in
theorem rows (ht : coeffX T 5 = Polynomial.X^15)
    (he : bracket 6 30 (quadratic H) T = rhs J A L) :
    2*flow 21 (coeffX T 3) = 5*flow 6 H*Polynomial.X^15 ∧
    2*flow 27 (coeffX T 1) = 3*flow 6 H*coeffX T 3-Polynomial.C J*Polynomial.X^19 ∧
    flow 6 H*coeffX T 1 = Polynomial.C J*Polynomial.X^19*(A^2-Polynomial.X^12*L) := by
  rw [lhs_eq,rhs_eq,add_mul] at he
  have h₄ := congrArg (fun P => coeffX P 4) he
  have h₂ := congrArg (fun P => coeffX P 2) he
  have h₀ := congrArg (fun P => coeffX P 0) he
  simp only [coeffX_add,coeffX_sub,coeffX_term_mul,coeffX_x_vertical,
    Finset.sum_range_succ,Finset.sum_range_zero,coeffX_dy,coeffX_dx] at h₄ h₂ h₀
  norm_num [ht,flow,GD.radial] at h₄ h₂ h₀ ⊢
  exact ⟨by linear_combination -h₄,by linear_combination -h₂,by linear_combination h₀⟩

theorem completed (hp : Bound (axis 0) P 2) (ha : coeffX P 1 = 2*A)
    (hc : coeffX P 2 = Polynomial.X^6) :
    subst (coordinate 6 A) (y K) (quadratic (Polynomial.X^6*border P-A^2)) = y K^6*P := by
  conv_rhs => rw [hp.expand_x]
  norm_num [quadratic,subst_vertical,coordinate,Finset.sum_range_succ,hc,ha,map_ofNat]
  ring

theorem impossible [CharZero K]
    (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 5)
    (hc : coeffX P 2 = Polynomial.X^6) (ht : coeffX Q 5 = Polynomial.X^15)
    (ha : (coeffX P 1).natDegree ≤ 6) (hj : J ≠ 0) (hl : L.natDegree = 1)
    (he : jac P Q = MvPolynomial.C J*(x K^2-vertical L)) : False := by
  let A := Polynomial.C (2:K)⁻¹*coeffX P 1
  have ha' : coeffX P 1 = 2*A := by
    unfold A
    rw [← mul_assoc,← map_ofNat (Polynomial.C : K →+* Polynomial K),← map_mul,
      mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  have h₁ := completed hp ha' hc
  have h₂ := lift_subst 6 A hq
  have hh := shifted h₁ h₂ he
  obtain ⟨hu,hv,h₀⟩ := rows ((lift_top _ _ _ _).trans ht) hh
  exact contradiction hj ((natDegree_C_mul_le _ _).trans ha) hl rfl hu hv h₀

end J2.Quintic
