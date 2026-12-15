module

public import J2.GD.Flux.Next

/-! # Flux primitives at arbitrary integral multiples of an inverse root -/

@[expose] public section
noncomputable section
namespace J2.GD.InverseJet
open MvPolynomial

variable {K : Type*} [Field K] {E F d t r n l m : ℕ} {P Q S : Plane K} {f : Polynomial K}
    {J : K} (h : InverseJet E t r n P S f)
include h

/-- Multiplying the inverse root exponent by m gives a primitive at the
index dE+F-dm, even when m does not divide E. -/
theorem flux_pow (hf : f ≠ 0) (Q : Plane K) (F d m : ℕ) :
    x K^n ∣ (E:Plane K)*(vertical f*localJac ((↑(d*E:ℕ):ℤ)-↑(d*m:ℕ)) F (P*S^m) Q) +
      (↑(m*(t*E+r):ℕ):Plane K)*(vertical (Polynomial.derivative f)*(P*S^m*J2.radial F Q)) -
      ((E:Plane K)-m)*(vertical f*(S^m*localJac (↑(d*E:ℕ)) F P Q)) := by
  have ht := ((h.along_x hf).mul_right (vertical f*pderiv 1 Q)).add
    ((h.along_y hf).mul_right (J2.radial F Q))
  apply x_pow_cancel (show border S ≠ 0 by rw [h.base]; exact pow_ne_zero _ hf)
  convert ht.neg_right.mul_left ((m:Plane K)*S^m) using 1
  simp only [localJac,J2.radial,pderiv_mul,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Int.cast_mul]
  linear_combination
    -(E:Plane K)*vertical f*P*x K*pderiv 1 Q*scaled_diff_pow S 0 m -
    (E:Plane K)*vertical f*P*((F:Plane K)*Q-x K*pderiv 0 Q)*scaled_diff_pow S 1 m

theorem extract_pow (hf : f ≠ 0) (hl : l < n)
    (he : (l:ℤ) = (↑(d*E:ℕ):ℤ)-↑(d*m:ℕ)+F) (Q : Plane K) :
    ∃ W : Polynomial K,
      -(E:Polynomial K)*(f*Polynomial.derivative W) +
        (↑(m*(t*E+r):ℕ):Polynomial K)*(Polynomial.derivative f*W) =
      ((E:Polynomial K)-m)*(f*coeffX (S^m*localJac (↑(d*E:ℕ)) F P Q) l) := by
  have hh := coeffX_eq (h.flux_pow hf Q F d m) hl
  refine ⟨coeffX (P*S^m*J2.radial F Q) l,?_⟩
  rw [← divergence,← he,coeffX_add,coeffX_nat,coeffX_nat,coeffX_vertical_mul,
    coeffX_vertical_mul,coeffX_sub,coeffX_radial,Int.cast_natCast,sub_self,zero_mul,
    coeffX_dy,sub_mul,coeffX_sub,coeffX_nat,coeffX_nat,coeffX_vertical_mul] at hh
  linear_combination hh

theorem first_double (hf : f ≠ 0) (hl : l+1 < n)
    (he : (↑(l+1:ℕ):ℤ) = (↑(d*E:ℕ):ℤ)-↑(d*2:ℕ)+F)
    (hj : localJac (↑(d*E:ℕ)) F P Q = C J*x K^l) :
    ∃ W : Polynomial K,
      E*f^r*((E:Polynomial K)*f*Polynomial.derivative W -
        (↑(2*(t*E+r):ℕ):Polynomial K)*Polynomial.derivative f*W) =
      2*((E:Polynomial K)-2)*Polynomial.C J*f^(2*t+1)*coeffX P 1 := by
  obtain ⟨W,hw⟩ := h.extract_pow hf hl he Q
  rw [hj,mul_left_comm (S^2),mul_comm _ (x K^l),← vertical_C,coeffX_vertical_mul,coeffX_pad,
    sq S,coeffX_mul] at hw
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,coeffX_zero,
    h.base,Nat.cast_ofNat] at hw
  refine ⟨W,?_⟩
  rw [pow_succ,two_mul t,pow_add]
  linear_combination -(E:Polynomial K)*f^r*hw -
    2*((E:Polynomial K)-2)*Polynomial.C J*f*f^t*h.first hf (by omega)

end J2.GD.InverseJet
