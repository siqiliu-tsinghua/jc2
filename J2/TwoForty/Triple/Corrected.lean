module

public import J2.TwoForty.Triple.Combine
public import J2.GD.Jet.Quotient
public import J2.GD.Positive.Simple

/-! # The corrected cubic relation at the simple fourfold split -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q W : Plane K} {f : Polynomial K} {J c d e : K} {i j : ℕ}

/-- The simple fourfold split after the 8/3 substitution. -/
structure Fourfold (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  ne : f ≠ 0
  degree : f.natDegree = 4
  order : f.rootMultiplicity 0 = 1
  first : border P = f^3
  second : border Q = f^4
  jn : J ≠ 0
  eqn : localJac 12 16 P Q = C J*x K^15
  clock : ∃ T : Polynomial K, ∃ t : K, t ≠ 0 ∧ T.natDegree = 9 ∧
    9*T*Polynomial.derivative f-4*f*Polynomial.derivative T = Polynomial.C t

namespace Fourfold
variable (h : Fourfold P Q f J)
include h

theorem bracket (c d e : K) :
    ∃ V, localJac 12 48 P (corrected P Q 4 c d e) = x K^15*V ∧
      border V = Polynomial.C (3*J)*f^8 := by
  have h₁ := localJac_correction (i := 1) (j := 2)
    (show (44:ℤ) = ↑(1:ℕ)*12+↑(2:ℕ)*16 by decide) (by decide : (44:ℤ) ≤ 48) P Q c
  have h₂ := localJac_correction (i := 2) (j := 1)
    (show (40:ℤ) = ↑(2:ℕ)*12+↑(1:ℕ)*16 by decide) (by decide : (40:ℤ) ≤ 48) P Q d
  have h₃ := localJac_correction (i := 3) (j := 0)
    (show (36:ℤ) = ↑(3:ℕ)*12+↑(0:ℕ)*16 by decide) (by decide : (36:ℤ) ≤ 48) P Q e
  rw [show ((48:ℤ)-44).toNat = 4 by decide] at h₁
  rw [show ((48:ℤ)-40).toNat = 2*4 by decide] at h₂
  rw [show ((48:ℤ)-36).toNat = 3*4 by decide] at h₃
  refine ⟨C J*(3*Q^2-2*C c*x K^4*P*Q-C d*x K^8*P^2),?_,?_⟩
  · rw [corrected,localJac_sub,localJac_sub,localJac_sub,localJac_sub,h₁,h₂,h₃]
    have ha : localJac 12 48 P (P^4) = 0 := by
      have ht := localJac_pow 12 12 P P 4
      rw [show localJac 12 12 P P = 0 by unfold localJac;ring,mul_zero] at ht
      exact ht
    rw [ha,show localJac 12 48 P (Q^3) =
      ↑(3:ℕ)*Q^(3-1)*localJac 12 16 P Q from localJac_pow 12 16 P Q 3,h.eqn]
    norm_num [map_ofNat]
    ring
  simp [h.second,map_ofNat]
  ring

theorem order12 : (border P).rootMultiplicity 0 = 3 := by
  rw [h.first,order_pow h.ne,h.order,mul_one]

theorem deg : (border P).natDegree = 12 := by
  rw [h.first,Polynomial.natDegree_pow,h.degree]

theorem nz : border P ≠ 0 := by rw [h.first];exact pow_ne_zero _ h.ne

end Fourfold

end J2.TwoForty.First
