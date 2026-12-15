module

public import J2.OuterFour.Split
public import J2.GD.Flux.Multiples
public import J2.GD.Flux.Common

/-! # The linear and quadratic primitive equations before taking rotation orbits -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

theorem primitive_one (hf : F ≠ 0) (hp : border P = F^3) (hn : J ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (hb : coeffX P 1 = 3*F^2*B) :
    ∃ N, F*derivative N-3*derivative F*N = F*B := by
  obtain ⟨t,S,ht,h⟩ := inverseJet (by decide : 0 < 3) hp 10
  obtain ⟨W,hw⟩ := h.first_double (d := 2) (F := 8) (l := 9) hf (by decide) (by decide) hj
  let v := 2*J/3
  have hv : 3*C v = 2*C J := by
    rw [← map_ofNat C,← map_mul,show 3*v = 2*J by unfold v; ring,map_mul,map_ofNat]
  have hh : (↑(1:ℕ):K[X])*F*derivative W - ↑(1*(2*t-1)+3:ℕ)*derivative F*W =
      F^(2*t-1+1)*(C v*B) := by
    rw [show 1*(2*t-1)+3 = 2*t+2 by omega,Nat.sub_add_cancel (by omega : 1 ≤ 2*t)]
    rw [hb,pow_succ F (2*t)] at hw
    push_cast at hw ⊢
    apply mul_left_cancel₀ (mul_ne_zero (show (9:K[X]) ≠ 0 by norm_num) (pow_ne_zero 3 hf))
    linear_combination hw - 3*F^3*F^(2*t)*B*hv
  obtain ⟨N,hN⟩ := cancel_shift (by decide : 0 < 1) hf hh
  have hv' : v ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hn) (by norm_num)
  refine ⟨C v⁻¹*N,?_⟩
  norm_num at hN
  rw [derivative_C_mul]
  have hc : C v⁻¹*C v = 1 := by rw [← map_mul,inv_mul_cancel₀ hv',map_one]
  linear_combination C v⁻¹*hN+F*B*hc

/-- Here A is the product of F and the second row of the cube root.
It is polynomial even at the fourfold poles. -/
theorem primitive_two (hf : F ≠ 0) (hp : border P = F^3) (hn : J ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (hb : coeffX P 1 = 3*F^2*B) (ha : coeffX P 2 = 3*F*(B^2+A)) :
    ∃ N, 2*F*derivative N-7*derivative F*N = F*(4*A-5*B^2) := by
  obtain ⟨t,S,ht,h⟩ := inverseJet (by decide : 0 < 2) hp 11
  obtain ⟨W,hw⟩ := h.second_shift (d := 3) (F := 8) (l := 9) hf (by decide) (by decide) hj
  let v := 3*J/8
  have hv : 8*C v = 3*C J := by
    rw [← map_ofNat C,← map_mul,show 8*v = 3*J by unfold v; ring,map_mul,map_ofNat]
  have hh : (2:K[X])*F*derivative W - ↑(2*(t-2)+7:ℕ)*derivative F*W =
      F^(t-2+1)*(C v*(4*A-5*B^2)) := by
    rw [show 2*(t-2)+7 = t*2+3 by omega]
    rw [hb,ha,show t+1 = t-2+1+2 by omega,pow_add F (t-2+1)] at hw
    push_cast at hw ⊢
    apply mul_left_cancel₀ (mul_ne_zero (show (8:K[X]) ≠ 0 by norm_num) (pow_ne_zero 6 hf))
    linear_combination hw - F^6*F^(t-2+1)*(4*A-5*B^2)*hv
  obtain ⟨N,hN⟩ := cancel_shift (by decide : 0 < 2) hf hh
  have hv' : v ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hn) (by norm_num)
  refine ⟨C v⁻¹*N,?_⟩
  norm_num at hN
  rw [derivative_C_mul]
  have hc : C v⁻¹*C v = 1 := by rw [← map_mul,inv_mul_cancel₀ hv',map_one]
  linear_combination C v⁻¹*hN+F*(4*A-5*B^2)*hc

end J2.OuterFour
