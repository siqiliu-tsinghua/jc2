module

public import J2.Double.Resonance

/-! # Exact small-bracket equation after trimming

The only surviving error is absorbed into T by adding a multiple of
X^(2d). This does not alter its border or the two highest rows of T².
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

variable {K : Type*} [Field K] {P Q V S T L R : Plane K} {d m γ : ℕ}

theorem pad_left (P V : Plane K) (c : K) (d : ℕ) :
    localJac (2*d) (3*d) (P+C c*x K^(2*d)) V = localJac (2*d) (3*d) P V := by
  have hr : radial (2*d) (x K^(2*d)) = 0 := by
    rw [radial,scaled_diff_pow,pderiv_X_self,mul_one]
    push_cast; ring
  have hd : pderiv 1 (x K^(2*d)) = 0 := by
    rw [pderiv_pow,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),mul_zero]
  rw [radial] at hr
  simp only [localJac,radial,map_add,pderiv_C_mul,hd]
  linear_combination C c * pderiv 1 V * hr

variable [CharZero K]

theorem absorb (h : P = S^2+C (2:K)*T) {c : K}
    (hv : localJac (2*d) (3*d) P (errorPoly Q S T L) =
      C c*(x K^(2*d)*localJac (2*d) d P S)) :
    let U := T+C (c/6)*x K^(2*d)
    localJac (2*d) (3*d) P Q =
      C (3:K)*(localJac (2*d) (3*d) U L - localJac d (4*d) S (U^2-S*L)) := by
  let U := T+C (c/6)*x K^(2*d)
  have he : localJac (2*d) (3*d) P (errorPoly Q S U L) = 0 := by
    unfold U
    rw [error_sub,show C (6:K)*(C (c/6)*x K^(2*d))*S = C c*(x K^(2*d)*S) by
      rw [← mul_assoc,← map_mul,show (6:K)*(c/6) = c by ring,mul_assoc],
      localJac_sub,hv,pad_root,sub_self]
  have hu : P+C (2*(c/6))*x K^(2*d) = S^2+C (2:K)*U := by
    rw [h,map_mul,show U = _ from rfl]
    ring
  have ht := error_identity d hu Q L
  rw [pad_left,pad_left,he,map_ofNat,map_ofNat] at ht
  dsimp only
  rw [map_ofNat]
  apply mul_left_cancel₀ (show (2:Plane K) ≠ 0 by norm_num)
  linear_combination -ht

theorem reduce_pair (hm : 0 < m) (hc : Nat.Coprime m d)
    (hp : MonicY P (2*m)) (hq : MonicY Q (3*m))
    (h : P = S^2+C (2:K)*T) (hs : MonicY S m)
    (ht : Bound (axis 1) T ((m:ℤ)-1)) (hl : Bound (axis 1) L ((m:ℤ)-2))
    (hr : Bound (axis 1) (T^2-S*L) ((m:ℤ)-1))
    (hj : Bound (axis 1) (localJac (2*d) (3*d) P Q) (2*(m:ℤ)-2)) :
    ∃ c : K, let U := T+C c*x K^(2*d)
      localJac (2*d) (3*d) P Q =
        C (3:K)*(localJac (2*d) (3*d) U L - localJac d (4*d) S (U^2-S*L)) := by
  have hps : Bound (axis 1) (localJac (2*d) d P S) (2*(m:ℤ)-2) := by
    rw [square_bracket _ h]
    exact ((ht.localJac hs.bound _ _).C_mul _).mono (by simp [axis]; omega)
  obtain ⟨c,he⟩ := trim hm hc hp hs hps (error_bound hm hq hs ht hl) (by omega)
    (error_bracket h hs ht hl hr hj)
  exact ⟨c/6,absorb h he⟩

end J2.Double
