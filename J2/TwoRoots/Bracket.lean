module

public import J2.TwoRoots.Variation
public import J2.Residue.Terminal

/-! # Coefficients 0, 1 and 4 of the transformed bracket -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K]

theorem border_dx (P : Plane K) : border (pderiv 0 P) = coeffX P 1 := by
  ext j
  rw [border_coeff,← entry,entry_dx,coeffX_coeff]
  simp

theorem coeffX_dy (P : Plane K) (i : ℕ) :
    coeffX (pderiv 1 P) i = Polynomial.derivative (coeffX P i) := by
  ext j
  rw [coeffX_coeff,entry_dy,Polynomial.coeff_derivative,coeffX_coeff]

theorem coeffX_radial (m : ℤ) (i : ℕ) (P : Plane K) :
    coeffX (radial m P) i = ((m:Polynomial K)-i)*coeffX P i := by
  have hh : coeffX ((m:Plane K)*P) i = (m:Polynomial K)*coeffX P i := by
    ext j
    rw [coeffX_coeff,← map_intCast (MvPolynomial.C (σ := Fin 2) (R := K)),entry,coeff_C_mul,
      ← map_intCast (Polynomial.C (R := K)),Polynomial.coeff_C_mul,coeffX_coeff]
    simp [entry]
  rw [radial,coeffX_sub,hh,sub_mul]
  congr 1
  cases i with
  | zero => simp
  | succ i =>
    rw [← pow_one (x K),add_comm i,coeffX_pad]
    ext j
    rw [coeffX_coeff,entry_dx,← Polynomial.C_eq_natCast,Polynomial.coeff_C_mul,coeffX_coeff]
    simp [add_comm,mul_comm]

theorem coeffX_x_vertical (p : Polynomial K) (n i : ℕ) :
    coeffX (x K^n*vertical p) i = if i = n then p else 0 := by
  ext j
  rw [coeffX_coeff,entry_x_vertical]
  split <;> simp

namespace TwoRoots
open Polynomial

def target (u L a c J : K) : Plane K :=
  x K^0*vertical (Polynomial.C J * Polynomial.X) +
  x K^1*vertical (Polynomial.C (J*u)) -
  x K^2*vertical (Polynomial.C (J*L)) +
  x K^3*vertical (Polynomial.C (J*(a*c))) +
  x K^4*vertical (Polynomial.C (J*a))

theorem target_eq (u L a c J : K) :
    target u L a c J = MvPolynomial.C J * (y K+MvPolynomial.C u*x K-
      MvPolynomial.C L*x K^2+MvPolynomial.C (a*c)*x K^3+MvPolynomial.C a*x K^4) := by
  simp [target]
  ring

variable [CharZero K] {T S : Plane K} {u L a c J : K}

theorem impossible (hT : Bound (axis 0) T 2) (hS : Bound (axis 0) S 3)
    (ha : 0 < (border T).natDegree) (hA : (border T).coeff 0 = 0)
    (hB : (border S).coeff 0 = 0)
    (hD : (coeffX T 1).natDegree+1 < (border T).natDegree)
    (hF : 2 ≤ (coeffX T 2).natDegree)
    (h₀ : (coeffX T 1).coeff 0 = u*(border T).coeff 1) (hJ : J ≠ 0) (hn : a ≠ 0)
    (he : localJac 2 3 T S = target u L a c J) : False := by
  have h := congrArg border he
  rw [border_localJac,target_eq] at h
  norm_num at h
  have h₁ := congrArg (fun P => coeffX P 1) he
  have h₄ := congrArg (fun P => coeffX P 4) he
  have hs : ∀ i : ℕ, 3 < i → coeffX S i = 0 := fun _ hi => hS.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 2 < i → coeffX T i = 0 := fun _ hi => hT.coeffX_zero (by omega)
  simp only [target,coeffX_add,coeffX_sub,coeffX_x_vertical] at h₁ h₄
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at h₁ h₄
  norm_num [hs,ht] at h₁ h₄
  have hd := variation ha hA hB hD h₀ hJ (by linear_combination h) (H := coeffX S 1)
    (by rw [map_mul]; linear_combination h₁)
  rw [hd] at h₄
  have he' : -(derivative (coeffX T 2))*coeffX S 2 = Polynomial.C (J*a) := by
    rw [map_mul]
    simp at h₄
    linear_combination h₄
  have hv : derivative (coeffX T 2) ∣ Polynomial.C (J*a) := ⟨-coeffX S 2,by rw [← he']; ring⟩
  have hh := natDegree_le_of_dvd hv (C_ne_zero.mpr (mul_ne_zero hJ hn))
  rw [natDegree_derivative,natDegree_C] at hh
  omega

end TwoRoots
end J2
