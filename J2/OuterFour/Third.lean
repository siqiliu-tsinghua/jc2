module

public import J2.OuterFour.Envelope

/-! # The third flux primitive from the inverse cube root -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial

open GD Approx

variable {K : Type*} [Field K] {P Q S : Plane K} {F A B D f u v h N : K[X]} {J : K} {n t : ℕ}

variable [CharZero K]

/-- The cubic coefficient of the inverse cube root. All denominators are
cleared by powers of the same leading polynomial. -/
theorem inverse_third (g : InverseJet 3 t 3 n P S F) (hf : F ≠ 0) (hn : 3 < n)
    (hb : coeffX P 1 = 3*F^2*B) (ha : coeffX P 2 = 3*F*(B^2+A))
    (hd : coeffX P 3 = B^3+6*B*A+3*D) :
    F^3*coeffX S 3 = F^t*(-B^3+2*B*A-D) := by
  have hs : F*coeffX S 1 = -F^t*B := by
    have he := g.first hf (by omega)
    rw [hb] at he
    norm_num at he
    apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) (pow_ne_zero 2 hf))
    linear_combination he
  have ht : F^2*coeffX S 2 = F^t*(B^2-A) := by
    have he := g.second hf (by omega)
    rw [hb,ha] at he
    norm_num at he
    apply mul_left_cancel₀ (mul_ne_zero (show (18:K[X]) ≠ 0 by norm_num) (pow_ne_zero 4 hf))
    linear_combination he
  have hp : x K^n ∣ (↑(3:ℕ):Plane K)*(P*J2.radial 0 S)+S*J2.radial 0 P := by
    convert (g.along_x hf).neg_right using 1
    simp only [J2.radial,Int.cast_zero]
    ring
  have he := coeffX_vanish hp hn
  rw [coeffX_add,coeffX_nat,coeffX_mul,coeffX_mul] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,
    coeffX_radial,coeffX_zero,g.origin,g.base,hb,ha,hd] at he
  norm_num at he
  apply mul_left_cancel₀ (show (9:K[X]) ≠ 0 by norm_num)
  linear_combination -he - 21*B*ht - 15*(B^2+A)*hs

theorem primitive_three [IsAlgClosed K] (hf : F ≠ 0) (hp : border P = F^3) (hn : J ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (hb : coeffX P 1 = 3*F^2*B) (ha : coeffX P 2 = 3*F*(B^2+A))
    (hd : coeffX P 3 = B^3+6*B*A+3*D) :
    ∃ N, F*derivative N-4*derivative F*N = F*(-B^3+2*B*A-D) := by
  obtain ⟨t,S,ht,g⟩ := inverseJet (by decide : 0 < 3) hp 12
  obtain ⟨W,hw⟩ := g.extract_shift (d := 2) (F := 8) (l := 9+3) hf (by decide) (by decide) Q
  change localJac (↑(2*3:ℕ)) (↑(8:ℕ)) P Q = _ at hj
  rw [hj,mul_left_comm S,mul_comm S (x K^9),← vertical_C,coeffX_vertical_mul,coeffX_pad] at hw
  have hs := inverse_third g hf (by decide) hb ha hd
  let v := -2*J/3
  have hv : 3*C v = -2*C J := by
    rw [← map_ofNat C,← map_mul,show 3*v = -2*J by unfold v; ring,map_mul,map_neg,map_ofNat]
  have hh : (↑(1:ℕ):K[X])*F*derivative W - ↑(1*(t-3)+4:ℕ)*derivative F*W =
      F^(t-3+1)*(C v*(-B^3+2*B*A-D)) := by
    rw [show 1*(t-3)+4 = t+1 by omega]
    push_cast at hw ⊢
    apply mul_left_cancel₀ (mul_ne_zero (show (3:K[X]) ≠ 0 by norm_num) (pow_ne_zero 3 hf))
    rw [mul_assoc 3, mul_assoc 3, ← mul_assoc (F^3) (F^(t-3+1)),← pow_add,
      show 3+(t-3+1) = t+1 by omega]
    linear_combination -F^3*hw - F^(t+1)*(-B^3+2*B*A-D)*hv - 2*C J*F*hs
  obtain ⟨N,hN⟩ := cancel_shift (by decide : 0 < 1) hf hh
  have hv' : v ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hn) (by norm_num)
  refine ⟨C v⁻¹*N,?_⟩
  norm_num at hN
  rw [derivative_C_mul]
  have hc : C v⁻¹*C v = 1 := by rw [← map_mul,inv_mul_cancel₀ hv',map_one]
  linear_combination C v⁻¹*hN+F*(-B^3+2*B*A-D)*hc

end J2.OuterFour
