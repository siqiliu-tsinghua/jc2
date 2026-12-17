module

public import J2.Seven345.Angles

/-! # Comparing the scales at 0 and 1 -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial SevenPair SevenPair.Angle Check.Horner

variable {K : Type*} [Field K] {x y r u v w a b l m L N : K}

theorem amplitudes (hl : L ≠ 0) (hn : N = -r*u^2*L)
    (he : L*amp x = -(N*amp y)) : amp x = r*u^2*amp y := by
  rw [hn] at he
  apply mul_left_cancel₀ hl
  linear_combination he

theorem scales (hs : sameSource x x r u) (hx : Angle.source x ≠ 0)
    (ha : amp x = r*u^2*amp x) (hn : amp x ≠ 0) : u^5 = 1 ∧ r = u^3 := by
  have h₁ := mul_right_cancel₀ hn (show r*u^2*amp x = 1*amp x by rw [← ha,one_mul])
  have h₂ := mul_right_cancel₀ hx (show r^8*u^11*Angle.source x = 1*Angle.source x by
    rw [← hs,one_mul])
  have hu : u^5 = 1 := by
    calc
      _ = (r^8*u^11)*u^5 := by rw [h₂,one_mul]
      _ = (r*u^2)^8 := by ring
      _ = 1 := by rw [h₁,one_pow]
  refine ⟨hu,?_⟩
  calc
    _ = (r*u^2)*u^3 := by rw [mul_assoc,← pow_add,hu,mul_one]
    _ = u^3 := by rw [h₁,one_mul]

variable [CharZero K]

theorem same_angle (hx : val x phi = 0) (hy : val y phi = 0) (hl : L ≠ 0) (hn : N ≠ 0)
    (ha : L*amp x = -(N*amp y)) (he : L^2*eight x = N^2*eight y) : x = y := by
  apply separated hx hy
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hl hn))
  calc
    _ = L^2*eight x*(N*amp y)^2 := by ring
    _ = N^2*eight y*(L*amp x)^2 := by rw [he,ha,neg_sq]
    _ = _ := by ring

theorem corrections (hx : val x phi = 0) (hr : r*u^2 = 1)
    (hc : (l*drift x)^2 = r^2*u^3*(m*drift x)^2)
    (h₀ : 2*(3*(L*amp x)) = L*(2*l^2*variation x-a*amp x))
    (h₁ : 2*(-3*(N*amp x)) = N*(2*m^2*variation x-b*amp x))
    (hl : L ≠ 0) (hn : N ≠ 0) :
    u*(a+6) = b-6 := by
  have he : u*l^2 = m^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (drift_ne hx))
    calc
      _ = u*(l*drift x)^2 := by ring
      _ = (r*u^2)^2*(m*drift x)^2 := by rw [hc]; ring
      _ = _ := by rw [hr]; ring
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hl hn) (amp_ne hx))
  linear_combination u*N*h₀-L*h₁+2*L*N*variation x*he

def logUnit (M : K[X]) (z ε : K) :=
  (7*M.eval z+ε*(derivative M).eval z)/(ε*M.eval z)

def ratio (M : K[X]) := M.eval 1/M.eval 0

omit [CharZero K] in
theorem logarithms {M : K[X]} (h₀ : M.eval 0 ≠ 0) (h₁ : M.eval 1 ≠ 0)
    (he : u*(logUnit M 0 (-1)+6) = logUnit M 1 1-6) :
    u*((derivative M).eval 0/M.eval 0-1) = 1+(derivative M).eval 1/M.eval 1 := by
  unfold logUnit at he
  field_simp at he ⊢
  linear_combination he

end J2.Seven345
