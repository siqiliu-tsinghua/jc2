module

public import J2.TwoFiftyTwo.DoubleCover.Frame

/-! # The reduced three-polynomial differential equation after cancelling the fourth power -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial OneNinetySix

variable {K : Type*} [Field K] {P Q H N T : Plane K} {a b c d t D E J k : K}

def equation (H N T : Plane K) :=
  2*H*localJac 3 5 H T+x K^2*localJac 4 5 N T-3*N*localJac 3 4 H N

set_option maxHeartbeats 800000 in
theorem bracket (H N T : Plane K) (k : K) :
    localJac 6 9 (H^2+x K^2*N+C k*x K^6) (2*H^3+3*H*(x K^2*N)+x K^4*T) =
      x K^4*equation H N T := by
  have h₂ (i : Fin 2) : pderiv i (2:Plane K) = 0 := by
    rw [← map_ofNat (C : K →+* Plane K),pderiv_C]
  have h₃ (i : Fin 2) : pderiv i (3:Plane K) = 0 := by
    rw [← map_ofNat (C : K →+* Plane K),pderiv_C]
  simp [equation,localJac,radial,h₂,h₃,x]
  ring

theorem Frame.equation (g : Frame H N T c d t D E J) :
    DoubleCover.equation H N T = 2*C J*(drift t c d^2+C D*x K^8+C E*x K^9) := by
  obtain ⟨P,Q,k,h,hp,hq⟩ := g.pair
  have he := bracket H N T k
  rw [← hp,← hq,← map_ofNat (C : K →+* Plane K) (n := 2),localJac_C_mul,h.source,
    map_ofNat] at he
  apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero 0 : x K ≠ 0))
  linear_combination -he

end J2.TwoFiftyTwo.DoubleCover
