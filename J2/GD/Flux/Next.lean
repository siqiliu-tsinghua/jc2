module

public import J2.GD.Flux.Extract

/-! # The first two flux primitives at general radial degree -/

@[expose] public section
noncomputable section
namespace J2.GD.InverseJet
open MvPolynomial

variable {K : Type*} [Field K] {E F d t r n l : ℕ} {P Q S : Plane K} {f : Polynomial K}
    {J : K} (h : InverseJet E t r n P S f)
include h

/-- At radial degree dE, the same inverse E-th root lowers the
degree of the first input by d. -/
theorem flux_shift (hf : f ≠ 0) (Q : Plane K) (F d : ℕ) :
    x K^n ∣ (E:Plane K)*(vertical f*localJac ((↑(d*E:ℕ):ℤ)-d) F (P*S) Q) +
      (↑(t*E+r:ℕ):Plane K)*(vertical (Polynomial.derivative f)*(P*S*J2.radial F Q)) -
      ((E:Plane K)-1)*(vertical f*(S*localJac (↑(d*E:ℕ)) F P Q)) := by
  have ht := ((h.along_x hf).mul_right (vertical f*pderiv 1 Q)).add
    ((h.along_y hf).mul_right (J2.radial F Q))
  convert ht.neg_right using 1
  simp only [localJac,J2.radial,pderiv_mul,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Int.cast_mul]
  ring

theorem extract_shift (hf : f ≠ 0) (hl : l < n)
    (he : (l:ℤ) = (↑(d*E:ℕ):ℤ)-d+F) (Q : Plane K) :
    ∃ W : Polynomial K,
      -(E:Polynomial K)*(f*Polynomial.derivative W) +
        (↑(t*E+r:ℕ):Polynomial K)*(Polynomial.derivative f*W) =
      ((E:Polynomial K)-1)*(f*coeffX (S*localJac (↑(d*E:ℕ)) F P Q) l) := by
  have hh := coeffX_eq (h.flux_shift hf Q F d) hl
  refine ⟨coeffX (P*S*J2.radial F Q) l,?_⟩
  rw [← divergence,← he,coeffX_add,coeffX_nat,coeffX_nat,coeffX_vertical_mul,
    coeffX_vertical_mul,coeffX_sub,coeffX_radial,Int.cast_natCast,sub_self,zero_mul,
    coeffX_dy,sub_mul,one_mul,coeffX_sub,coeffX_nat,coeffX_vertical_mul] at hh
  linear_combination hh

theorem first_shift (hf : f ≠ 0) (hl : l+1 < n)
    (he : (↑(l+1:ℕ):ℤ) = (↑(d*E:ℕ):ℤ)-d+F)
    (hj : localJac (↑(d*E:ℕ)) F P Q = C J*x K^l) :
    ∃ W : Polynomial K,
      E*f^r*((E:Polynomial K)*f*Polynomial.derivative W -
        (↑(t*E+r:ℕ):Polynomial K)*Polynomial.derivative f*W) =
      ((E:Polynomial K)-1)*Polynomial.C J*f^(t+1)*coeffX P 1 := by
  obtain ⟨W,hw⟩ := h.extract_shift hf hl he Q
  rw [hj,mul_left_comm S,mul_comm S (x K^l),← vertical_C,coeffX_vertical_mul,coeffX_pad] at hw
  have h₁ := h.first hf (by omega)
  refine ⟨W,?_⟩
  rw [pow_succ]
  linear_combination -E*f^r*hw - ((E:Polynomial K)-1)*Polynomial.C J*f*h₁

theorem second (hf : f ≠ 0) (hn : 2 < n) :
    2*(E:Polynomial K)^2*(f^r)^2*coeffX S 2 =
      f^t*(((E:Polynomial K)+1)*(coeffX P 1)^2-2*E*f^r*coeffX P 2) := by
  have hd : x K^n ∣ (E:Plane K)*(P*J2.radial 0 S)+S*J2.radial 0 P := by
    convert (h.along_x hf).neg_right using 1
    simp only [J2.radial,Int.cast_zero]
    ring
  have hh := coeffX_vanish hd hn
  rw [coeffX_add,coeffX_nat,coeffX_mul,coeffX_mul] at hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,
    coeffX_radial,coeffX_zero,h.origin,h.base] at hh
  norm_num at hh
  linear_combination -E*f^r*hh - ((E:Polynomial K)+1)*coeffX P 1*(h.first hf (by omega))

theorem second_shift (hf : f ≠ 0) (hl : l+2 < n)
    (he : (↑(l+2:ℕ):ℤ) = (↑(d*E:ℕ):ℤ)-d+F)
    (hj : localJac (↑(d*E:ℕ)) F P Q = C J*x K^l) :
    ∃ W : Polynomial K,
      2*(E:Polynomial K)^2*(f^r)^2*((E:Polynomial K)*f*Polynomial.derivative W -
        (↑(t*E+r:ℕ):Polynomial K)*Polynomial.derivative f*W) =
      -((E:Polynomial K)-1)*Polynomial.C J*f^(t+1)*
        (((E:Polynomial K)+1)*(coeffX P 1)^2-2*E*f^r*coeffX P 2) := by
  obtain ⟨W,hw⟩ := h.extract_shift hf hl he Q
  rw [hj,mul_left_comm S,mul_comm S (x K^l),← vertical_C,coeffX_vertical_mul,coeffX_pad] at hw
  refine ⟨W,?_⟩
  rw [pow_succ]
  linear_combination -2*(E:Polynomial K)^2*(f^r)^2*hw -
    ((E:Polynomial K)-1)*Polynomial.C J*f*(h.second hf (by omega))

end J2.GD.InverseJet
