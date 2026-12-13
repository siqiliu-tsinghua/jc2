module

public import J2.Twisted.Trim

/-! # Replacing the negative Laurent part by the remainder of T² on division by S -/

@[expose] public section
noncomputable section
namespace J2.Twisted
open MvPolynomial
open Double (errorPoly error_bound error_sub)

variable {K : Type*} [Field K] {P Q S T L : Plane K} {d : ℕ} {h : Polynomial K} {c : K}

theorem cleared (h : Polynomial K) (E F : ℤ) (P Q : Plane K) :
    x K*br h E F P Q = x K*along (Polynomial.derivative h)*localJac E F P Q -
      along (Polynomial.X*Polynomial.derivative h-h)*localJac 0 0 P Q := by
  rw [bracket]
  simp only [localJac,radial,Int.cast_zero,jac]
  ring

theorem error (he : P = S^2+C (2:K)*T) (h : Polynomial K) (Q L : Plane K) :
    br h 2 3 P (errorPoly Q S T L) = C (2:K)*br h 2 3 P Q +
      C (6:K)*br h 1 4 S (T^2-S*L) - C (6:K)*br h 2 3 T L := by
  have h₁ := Double.error_identity 1 he Q L
  have h₀ := Double.error_identity 0 he Q L
  simp only [mul_one,mul_zero] at h₁ h₀
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  rw [mul_sub,mul_add,mul_left_comm (x K) (C _),mul_left_comm (x K) (C _),
    mul_left_comm (x K) (C _),cleared,cleared,cleared,cleared,h₁,h₀]
  ring

theorem square (he : P = S^2+C (2:K)*T) (h : Polynomial K) :
    br h 2 1 P S = C (2:K)*br h 2 1 T S := by
  rw [he]
  norm_num [br,op,pderiv_mul,pderiv_pow]
  ring

theorem pad_left (h : Polynomial K) (c : K) (P V : Plane K) :
    br h 2 3 (P+C c*along h^2) V = br h 2 3 P V := by
  have hd : pderiv 1 (along h^2) = 0 := by rw [pderiv_pow,along_dy,mul_zero]
  have hr := log_pow h 2
  rw [Nat.cast_ofNat] at hr
  simp only [br,op,map_add,pderiv_C_mul,hd,Int.cast_ofNat]
  linear_combination -C c*pderiv 1 V*hr

def plus (S T L : Plane K) := C (2:K)*S^3+C (6:K)*(S*T)+C (3:K)*L

theorem plus_error (Q S T L : Plane K) : plus S T L = C (2:K)*Q-errorPoly Q S T L := by
  unfold plus errorPoly
  ring

variable [CharZero K]

theorem absorb (he : P = S^2+C (2:K)*T)
    (hv : br h 2 3 P (errorPoly Q S T L) = C c*(along h^2*br h 2 1 P S))
    (hb : h.eval 0 = 0 → border (errorPoly Q S T L) = 0) :
    let U := T+C (c/6)*along h^2
    br h 2 3 P Q = C (3:K)*(br h 2 3 U L - br h 1 4 S (U^2-S*L)) ∧
    (h.eval 0 = 0 → border (plus S U L) = Polynomial.C (2:K)*border Q) := by
  let U := T+C (c/6)*along h^2
  have hz : br h 2 3 P (errorPoly Q S U L) = 0 := by
    unfold U
    rw [error_sub,show C (6:K)*(C (c/6)*along h^2)*S = C c*(along h^2*S) by
      rw [← mul_assoc,← map_mul,show (6:K)*(c/6) = c by ring,mul_assoc],
      sub,hv,show (3:ℤ) = 1+↑(2:ℕ) by decide,pad,sub_self]
  have hu : P+C (2*(c/6))*along h^2 = S^2+C (2:K)*U := by
    rw [he,map_mul,show U = _ from rfl]
    ring
  have ht := error hu h Q L
  rw [pad_left,pad_left,hz,map_ofNat,map_ofNat] at ht
  refine ⟨?_,fun h₀ => ?_⟩
  · rw [map_ofNat]
    apply mul_left_cancel₀ (show (2:Plane K) ≠ 0 by norm_num)
    linear_combination -ht
  · rw [plus_error Q,error_sub]
    simp [border_along,h₀,hb h₀]

theorem reduce (hd : 0 < d) (hh : Simple h) (hp : MonicY P (2*d)) (hq : MonicY Q (3*d))
    (he : P = S^2+C (2:K)*T) (hs : MonicY S d)
    (ht : Bound (axis 1) T ((d:ℤ)-1)) (hl : Bound (axis 1) L ((d:ℤ)-2))
    (hr : Bound (axis 1) (T^2-S*L) ((d:ℤ)-1))
    (hj : Bound (axis 1) (br h 2 3 P Q) (2*(d:ℤ)-2)) :
    ∃ b : K, let U := T+C b*along h^2
      br h 2 3 P Q = C (3:K)*(br h 2 3 U L - br h 1 4 S (U^2-S*L)) ∧
      (h.eval 0 = 0 → border (plus S U L) = Polynomial.C (2:K)*border Q) := by
  have hps : Bound (axis 1) (br h 2 1 P S) (2*(d:ℤ)-2) := by
    rw [square he]
    exact ((bound _ _ _ ht hs.bound).C_mul _).mono (by omega)
  have hb := error_bound hd hq hs ht hl
  have hj' : Bound (axis 1) (br h 2 3 P (errorPoly Q S T L)) (2*(d:ℤ)-2) := by
    rw [error he]
    exact ((hj.C_mul _).add (((bound _ _ _ hs.bound hr).C_mul _).mono (by omega))).sub
      (((bound _ _ _ ht hl).C_mul _).mono (by omega))
  obtain ⟨c,hc,hz⟩ := trim hd hh hp hs hps hb (by omega) hj'
  exact ⟨c/6,absorb he hc hz⟩

end J2.Twisted
