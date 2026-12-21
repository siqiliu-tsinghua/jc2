module

public import J2.Five400.Physical
public import J2.FourClusters.Eliminate
public import J2.TwoRoots.Linear

/-! # Restrict the determinant to the quintic curve -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}




open FourClusters (plug)
open MvPolynomial (pderiv)

/-- Clear the denominator in H(-F(y)/y,y). The identity holds in the
polynomial ring, so that we can differentiate it along the curve. -/
theorem restrict_curve (F : K[X]) (H : Plane K) :
    ∃ (n : ℕ) (p : K[X]) (R : Plane K), y K^n*H = vertical p+curve F*R := by
  induction H using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,0,by simp⟩
  | add H G h g =>
    obtain ⟨m,p,R,hr⟩ := h
    obtain ⟨n,q,S,hs⟩ := g
    refine ⟨m+n,X^n*p+X^m*q,y K^n*R+y K^m*S,?_⟩
    rw [pow_add,map_add,map_mul,map_mul,map_pow,map_pow,vertical_X]
    linear_combination y K^n*hr+y K^m*hs
  | mul_X H i h =>
    obtain ⟨m,p,R,hr⟩ := h
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change ∃ n p R, y K^n*(H*x K) = vertical p+curve F*R
      refine ⟨m+1,-(F*p),vertical p+y K*x K*R,?_⟩
      rw [pow_succ,map_neg,map_mul]
      unfold curve at *
      linear_combination y K*x K*hr
    · refine ⟨m,p*X,R*y K,?_⟩
      rw [map_mul,vertical_X]
      change y K^m*(H*y K) = _
      linear_combination y K*hr

theorem curve_dy (F : K[X]) : jac (curve F) (y K) = y K := by
  rw [curve,jac_add_left,jac_mul_left,jac_self,jac_y (vertical _),vertical_dx]
  simp [y]

theorem curve_pow (F : K[X]) (n : ℕ) : jac (curve F) (y K^n) = n*y K^n := by
  cases n with
  | zero => simp [jac]
  | succ n =>
    rw [jac_pow_right,curve_dy,Nat.add_sub_cancel,mul_assoc,← pow_succ]

theorem curve_vertical (F p : K[X]) :
    jac (curve F) (vertical p) = y K*vertical (derivative p) := by
  rw [jac,vertical_dx,vertical_dy,← jac_y,curve_dy,mul_zero,sub_zero]

theorem Physical.on_curve (s₀ : Physical H T F J e) (hz : t*z+F.eval z = 0) :
    e*plug t z H*plug t z (jac (curve F) H) = J*t^2 := by
  have he : plug t z (curve F) = 0 := by simpa [curve] using hz
  have hj := congrArg (plug t z) s₀.eqn
  simp only [jac_add_right,jac_mul_left,jac_mul_right,jac_C_right,jac_self,
    map_mul,map_add,map_pow,FourClusters.plug_C,FourClusters.plug_x,he,
    zero_mul,mul_zero,zero_add,add_zero] at hj
  linear_combination hj

theorem curve_reads (hz : t*z+F.eval z = 0)
    (hr : y K^n*H = vertical p+curve F*R) :
    p.eval z = z^n*plug t z H ∧
    z*(derivative p).eval z-(n:K)*p.eval z = z^n*plug t z (jac (curve F) H) := by
  have he : plug t z (curve F) = 0 := by simpa [curve] using hz
  have ht := congrArg (plug t z) hr
  simp only [map_mul,map_add,map_pow,FourClusters.plug_y,FourClusters.plug_vertical,
    he,zero_mul,add_zero] at ht
  refine ⟨ht.symm,?_⟩
  have hj := congrArg (jac (curve F)) hr
  rw [jac_mul_right,curve_pow,jac_add_right,curve_vertical,jac_mul_right,jac_self] at hj
  have hv := congrArg (plug t z) hj
  simp only [map_mul,map_add,map_natCast,map_pow,FourClusters.plug_y,
    FourClusters.plug_vertical,he,zero_mul,add_zero,mul_zero] at hv
  linear_combination -hv+n*ht

theorem Physical.restriction [CharZero K] (s₀ : Physical H T F J e)
    (hr : y K^n*H = vertical p+curve F*R) :
    C e*X^2*p*(X*derivative p-(n:K[X])*p) = C J*X^(2*n)*F^2 := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  let t := -F.eval z/z
  have ht : t*z+F.eval z = 0 := by rw [div_mul_cancel₀ _ hz,neg_add_cancel]
  obtain ⟨h₁,h₂⟩ := curve_reads ht hr
  change eval z _ = eval z _
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_natCast]
  rw [h₂,h₁,show F.eval z = -(t*z) by linear_combination ht,pow_mul']
  linear_combination z^2*(z^n)^2*s₀.on_curve ht

end J2.Five400
