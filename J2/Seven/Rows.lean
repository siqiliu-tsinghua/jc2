module

public import J2.Seven.Ode

/-! # Reading the equation on the first nonzero coefficient -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Seven

variable {K : Type*} [Field K] {P Q Z U : Plane K} {α J : K} {i j n : ℕ}

theorem br_pad (P Z : Plane K) (i : ℕ) :
    br 8 24 P (x K^i*Z) =
      x K^i*(radial 8 P*twist 24 Z - twist 8 P*radial (24-i) Z) := by
  have hr : radial 24 (x K^i*Z) = x K^i*radial (24-i) Z := by
    have ht := radial_mul i (24-i) (x K^i) Z
    rw [add_sub_cancel,show radial i (x K^i) = 0 by
      rw [radial,Int.cast_natCast,scaled_diff_pow,pderiv_X_self,mul_one,sub_self],zero_mul,zero_add] at ht
    exact ht
  rw [br,hr]
  simp only [twist,pderiv_mul,pderiv_pow,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  ring

theorem Frame.initial (h : Frame P Q α J) : x K^1 ∣ Q^2-P^3 := by
  rw [pow_one]
  exact x_dvd (by rw [map_sub,map_pow,map_pow,h.first,h.second,← pow_mul,← pow_mul]; ring)

theorem Frame.defect (h : Frame P Q α J) :
    br 8 24 P (Q^2-P^3) = 8*C J*Q*x K^17 := by
  have he := h.equation
  norm_num [br,twist,radial,pderiv_pow,map_ofNat] at he ⊢
  linear_combination 2*Q*he

theorem Frame.row [CharZero K] (h : Frame P Q α J)
    (hi : i ≤ 17) (he : U = x K^i*Z) (hb : br 8 24 P U = 8*C J*Q*x K^17) :
    ode α i (border Z) = Polynomial.C J*lin α^2*border (x K^(17-i)) := by
  rw [he,br_pad] at hb
  have ht : radial 8 P*twist 24 Z - twist 8 P*radial (24-i) Z = 8*C J*Q*x K^(17-i) := by
    apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero 0 : x K ≠ 0))
    rw [hb,mul_left_comm _ (8*C J*Q),← pow_add,Nat.add_sub_cancel' hi]
  have hh := congrArg border ht
  simp only [radial,twist,map_mul,map_sub,map_intCast,map_ofNat,border_x,border_y,border_C,
    border_dy,h.first,h.second,Polynomial.derivative_pow] at hh
  norm_num [map_ofNat] at hh
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8:Polynomial K) ≠ 0)
    (Polynomial.X_sub_C_ne_zero α))
  rw [ode,map_pow,border_x]
  linear_combination hh

variable [CharZero K]

theorem Frame.rel (h : Frame P Q α J) (hi : i < 17) (he : Q^2-P^3 = x K^i*Z) :
    ode α i (border Z) = 0 := by
  rw [h.row hi.le he h.defect,map_pow,border_x,zero_pow (by omega : 17-i ≠ 0),mul_zero]

theorem Frame.next (h : Frame P Q α J) (hi : i < 17) (hn : ¬4 ∣ i)
    (hd : x K^i ∣ Q^2-P^3) : x K^(i+1) ∣ Q^2-P^3 := by
  obtain ⟨Z,he⟩ := hd
  rw [he,pow_succ]
  exact mul_dvd_mul_left _ (x_dvd (ode_vanish h.an hn (h.rel hi he)))

theorem Frame.step (h : Frame P Q α J) (hi : i+2 < 17) (hn : i % 4 = 1)
    (hd : x K^i ∣ Q^2-P^3) : x K^(i+3) ∣ Q^2-P^3 :=
  h.next hi (by omega) (h.next (by omega) (by omega) (h.next (by omega) (by omega) hd))

end J2.Seven
