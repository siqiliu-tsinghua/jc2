module

public import J2.Residue.NextAmplitude

/-! # Residues of the first two angular variations -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Residue

variable {K : Type*} [Field K] {A B a b : K[X]} {z v w c u t r : K} {j : ℕ}

/-- Variations in W, where the compressed variable is W⁻³. -/
structure Move (A B a b : K[X]) (w c : K) : Prop where
  first : a = C w*(X^2*derivative A-X*A)
  second : 2*b = C w*(2*X^2*derivative B-3*X*B)-C c*A

structure Flow (A B a b : K[X]) (z v c : K) : Prop where
  first : 3*a = 3*(C z+C v*X^3)*derivative A-6*C v*X^2*A+C c
  second : b = (C z+C v*X^3)*derivative B-3*C v*X^2*B

theorem Move.read (h : Move A B a b w c) (ha : 2 ≤ A.natDegree)
    (hu : Amplitude A (X^(j+1)*B) u)
    (ht : Amplitude (A^2) (A*(X^j*b)-a*(X^j*B)) t) :
    2*t = -(2*(j:K)+5)*w*u := by
  have hv := ((Amplitude.deriv ha (X^(j+2)*B)).scale (2*w)).sub
    (hu.extend.scale ((2*(j:K)+5)*w))
  rw [mul_zero,zero_sub,← neg_mul,← neg_mul] at hv
  apply (ht.scale 2).unique
  apply hv.congr
  refine ⟨-C c*X^j,?_⟩
  rw [derivative_mul,derivative_pow,derivative_X,C_eq_natCast]
  simp only [map_mul,map_natCast,map_ofNat,map_add,Nat.cast_add,Nat.cast_ofNat,pow_add,
    show j+2-1 = j+1 by omega,pow_one]
  linear_combination A*X^j*h.second-2*X^j*B*h.first

theorem Flow.read [CharZero K] (h : Flow A B a b z v c) (ha : 2 ≤ A.natDegree)
    (hd : B.natDegree+j+3 ≤ 2*A.natDegree)
    (hu : Amplitude A (X^j*B) u) (hr : Amplitude A (X^(j+3)*B) r)
    (ht : Amplitude (A^2) (A*(X^(j+1)*b)-a*(X^(j+1)*B)) t) :
    t = -((j:K)+1)*z*u-((j:K)+5)*v*r := by
  have hh := Amplitude.deriv ha (X^(j+1)*(C z+C v*X^3)*B)
  have hs : Amplitude (A^2) (X^(j+1)*B) 0 := by
    apply Amplitude.small
    rw [natDegree_pow]
    refine (Nat.add_le_add natDegree_mul_le le_rfl).trans ?_
    rw [natDegree_X_pow]
    omega
  have hw := ((((hh.scale 3).sub (hu.extend.scale (3*((j:K)+1)*z))).sub
    (hr.extend.scale (3*((j:K)+5)*v))).sub (hs.scale c))
  apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
  have he : 3*(-((j:K)+1)*z*u-((j:K)+5)*v*r) =
      3*0-3*((j:K)+1)*z*u-3*((j:K)+5)*v*r-c*0 := by ring
  rw [he]
  apply (ht.scale 3).unique
  apply hw.congr
  refine ⟨0,?_⟩
  simp only [derivative_mul,derivative_C,derivative_pow,derivative_X,
    Nat.cast_add,Nat.cast_one,map_mul,map_natCast,map_ofNat,map_add,
    Nat.add_sub_cancel,show 3-1 = 2 by rfl]
  simp only [pow_add,pow_one]
  norm_num
  linear_combination 3*A*X^j*X*h.second-X^j*X*B*h.first

end J2.Seventeen
