module

public import J2.TwoFiftyTwo.DoubleCover.Cubic

/-! # Decomposing the two outputs around a common cubic -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial

variable {K : Type*} [Field K] {P Q H N T : Plane K} {a b c d t D E J k : K}

/-- We keep twice the second output to avoid denominators. The constant of the
first output does not enter the bracket, so it stays outside the remainder. -/
structure Frame (H N T : Plane K) (c d t D E J : K) : Prop where
  h : Root H
  n : Remainder N
  bound : Bound ordinary T 5
  pair : ∃ (P Q : Plane K) (k : K), UnitPair P Q c d t D E J ∧
    P = H^2+x K^2*N+C k*x K^6 ∧ 2*Q = 2*H^3+3*H*(x K^2*N)+x K^4*T

variable [CharZero K]

theorem UnitPair.frame [IsAlgClosed K] (g : UnitPair P Q c d t D E J) :
    ∃ H N T, Frame H N T c d t D E J := by
  obtain ⟨f,hf⟩ := g.head
  obtain ⟨V,hv,hh,he⟩ := g.correct hf
  obtain ⟨H,N,k,hH,hN,h₀,hP⟩ := hv.root hh (hh.jet he)
  let W := 2*H^3+3*H*(x K^2*N)
  have hw : border (2*V+W) ≠ 0 := by
    have ha : border (2*V+W) = 4*f^3 := by
      simp [W,hh.right,h₀,map_ofNat]
      ring
    rw [ha]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hh.monic.ne_zero)
  have hd : x K^4 ∣ (2*V+W)*(2*V-W) := by
    have hd' : x K^4 ∣ 4*P^3-W^2 := by
      let A := H^2+x K^2*N
      refine ⟨N^2*(3*H^2+4*x K^2*N)+4*C k*x K^2*(P^2+P*A+A^2),?_⟩
      rw [hP]
      unfold W A
      ring
    convert (dvd_mul_of_dvd_right he (4:Plane K)).add hd' using 1
    ring
  obtain ⟨T,hT⟩ := x_pow_cancel hw hd
  refine ⟨H,N,T,hH,hN,?_,P,V,k,hv,hP,?_⟩
  · apply unpad (r := 4) (m := 5)
    rw [← hT]
    unfold W
    rw [← map_ofNat (C : K →+* Plane K) (n := 2),
      ← map_ofNat (C : K →+* Plane K) (n := 3)]
    exact (hv.right.degree.C_mul 2).sub (((hH.bound.pow 3).C_mul 2).add
      ((hH.bound.C_mul 3).mul (((bound_x _ _).pow 2).mul hN.bound)))
  · rw [← hT]
    unfold W
    ring

end J2.TwoFiftyTwo.DoubleCover
