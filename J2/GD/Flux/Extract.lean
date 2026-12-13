module

public import J2.GD.Flux.Derivative

/-!
# The coefficient of a local Jacobian as a univariate derivative

At index E+F-1 the radial part vanishes identically. The remaining
identity gives the first nontrivial primitive at defect two.
-/

@[expose] public section
noncomputable section
namespace J2.GD
open MvPolynomial

variable {K : Type*} [Field K] {E F t r n l : ℕ} {P Q S : Plane K} {f : Polynomial K}
  {J : K}

theorem divergence (E F : ℤ) (A B : Plane K) :
    J2.radial (E+F) (A*pderiv 1 B) - pderiv 1 (A*J2.radial F B) = localJac E F A B := by
  rw [radial_mul,pderiv_mul,localJac]
  have hh : pderiv 1 (J2.radial F B) = J2.radial F (pderiv 1 B) := by
    rw [J2.radial,map_sub,← map_intCast (C : K →+* Plane K),pderiv_C_mul,pderiv_mul,
      pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),zero_mul,zero_add,pderiv_comm,J2.radial,map_intCast]
  rw [hh]
  ring

namespace InverseJet
variable (h : InverseJet E t r n P S f)
include h

theorem flux (hf : f ≠ 0) (Q : Plane K) (F : ℕ) :
    x K^n ∣ (E:Plane K)*(vertical f*localJac ((E:ℤ)-1) F (P*S) Q) +
      (↑(t*E+r:ℕ):Plane K)*(vertical (Polynomial.derivative f)*(P*S*J2.radial F Q)) -
      ((E:Plane K)-1)*(vertical f*(S*localJac E F P Q)) := by
  have ht := ((h.along_x hf).mul_right (vertical f*pderiv 1 Q)).add
    ((h.along_y hf).mul_right (J2.radial F Q))
  convert ht.neg_right using 1
  simp only [localJac,J2.radial,pderiv_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast]
  ring

theorem extract (hf : f ≠ 0) (hl : l < n) (he : (l:ℤ) = (E:ℤ)-1+F) (Q : Plane K) :
    ∃ W : Polynomial K,
      -(E:Polynomial K)*(f*Polynomial.derivative W) +
        (↑(t*E+r:ℕ):Polynomial K)*(Polynomial.derivative f*W) =
      ((E:Polynomial K)-1)*(f*coeffX (S*localJac E F P Q) l) := by
  have hh := coeffX_eq (h.flux hf Q F) hl
  refine ⟨coeffX (P*S*J2.radial F Q) l,?_⟩
  rw [← divergence,← he,coeffX_add,coeffX_nat,coeffX_nat,coeffX_vertical_mul,
    coeffX_vertical_mul,coeffX_sub,coeffX_radial,Int.cast_natCast,sub_self,zero_mul,
    coeffX_dy,sub_mul,one_mul,coeffX_sub,coeffX_nat,coeffX_vertical_mul] at hh
  linear_combination hh

theorem primitive (hf : f ≠ 0) (hl : l+1 < n) (he : (l+1:ℕ) = E+F-1)
    (hj : localJac E F P Q = C J*x K^l) :
    ∃ W : Polynomial K,
      E*f^r*((E:Polynomial K)*f*Polynomial.derivative W -
        (↑(t*E+r:ℕ):Polynomial K)*Polynomial.derivative f*W) =
      ((E:Polynomial K)-1)*Polynomial.C J*f^(t+1)*coeffX P 1 := by
  obtain ⟨W,hw⟩ := h.extract hf hl (F := F) (by omega) Q
  rw [hj,mul_left_comm S,mul_comm S (x K^l),← vertical_C,coeffX_vertical_mul,coeffX_pad] at hw
  have h₁ := h.first hf (by omega)
  refine ⟨W,?_⟩
  rw [pow_succ]
  linear_combination -E*f^r*hw - ((E:Polynomial K)-1)*Polynomial.C J*f*h₁

end InverseJet
end J2.GD
