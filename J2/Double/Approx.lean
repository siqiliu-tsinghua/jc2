module

public import J2.Double.Normalize
public import J2.Coefficients.Leading

/-! # Polynomial approximation to the square and cube

The remainder of division of T² by S replaces the negative coefficients
of a Laurent expansion. All identities are exact in the polynomial ring.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

variable {K : Type*} [Field K] {P Q S T L R : Plane K} {d : ℤ} {m : ℕ}

/-- Two times the difference between Q and the polynomial part of the expansion. -/
def errorPoly (Q S T L : Plane K) :=
  C (2:K)*(Q-S^3)-C (6:K)*(S*T)-C (3:K)*L

set_option maxHeartbeats 600000 in
theorem error_identity (d : ℤ) (h : P = S^2+C (2:K)*T) (Q L : Plane K) :
    localJac (2*d) (3*d) P (errorPoly Q S T L) =
      C (2:K)*localJac (2*d) (3*d) P Q +
      C (6:K)*localJac d (4*d) S (T^2-S*L) - C (6:K)*localJac (2*d) (3*d) T L := by
  rw [h]
  simp only [errorPoly,localJac,radial,map_sub,map_add,pderiv_mul,pderiv_pow,
    Int.cast_mul,Int.cast_ofNat,pderiv_C]
  norm_num [map_ofNat]
  ring

theorem square_bracket (d : ℤ) (h : P = S^2+C (2:K)*T) :
    localJac (2*d) d P S = C (2:K)*localJac (2*d) d T S := by
  rw [h]
  simp only [localJac,radial,map_add,pderiv_C_mul,pderiv_pow,Int.cast_mul,Int.cast_ofNat]
  norm_num; ring

theorem error_bound (hm : 0 < m) (hq : MonicY Q (3*m)) (hs : MonicY S m)
    (ht : Bound (axis 1) T ((m:ℤ)-1)) (hl : Bound (axis 1) L ((m:ℤ)-2)) :
    Bound (axis 1) (errorPoly Q S T L) ((↑(3*m : ℕ):ℤ)-1) :=
  (((hq.sub (hs.pow 3)).C_mul _).sub (((hs.bound.mul ht).C_mul _).mono (by omega))).sub
    ((hl.C_mul _).mono (by omega))

theorem error_bracket (h : P = S^2+C (2:K)*T) (hs : MonicY S m)
    (ht : Bound (axis 1) T ((m:ℤ)-1)) (hl : Bound (axis 1) L ((m:ℤ)-2))
    (hr : Bound (axis 1) (T^2-S*L) ((m:ℤ)-1))
    (hj : Bound (axis 1) (localJac (2*d) (3*d) P Q) (2*(m:ℤ)-2)) :
    Bound (axis 1) (localJac (2*d) (3*d) P (errorPoly Q S T L)) (2*(m:ℤ)-2) := by
  rw [error_identity d h]
  refine ((hj.C_mul _).add (((hs.bound.localJac hr _ _).C_mul _).mono ?_)).sub
    (((ht.localJac hl _ _).C_mul _).mono ?_) <;> simp [axis] <;> omega

theorem error_sub (Q S T L W : Plane K) :
    errorPoly Q S (T+W) L = errorPoly Q S T L-C (6:K)*W*S := by
  unfold errorPoly
  ring

end J2.Double
