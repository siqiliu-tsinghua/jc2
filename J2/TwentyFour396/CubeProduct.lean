module

public import J2.TwentyFour396.Layers
public import J2.GD.Jet.Agree

/-! # Multiplying the three unit coefficients and their first displacements -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial GD

variable {K : Type*} [Field K] {n : ℕ} {f g p q : K[X]}

theorem weight_agree (r : K → K) (h : Agree n f g) : Agree n (weight r f) (weight r g) :=
  Agree.of_coeff fun i hi => by rw [weight_coeff,weight_coeff,h.coeff hi]

theorem weight_sub (r : K → K) (f g : K[X]) :
    weight r (f-g) = weight r f-weight r g := by
  ext i
  rw [weight_coeff,coeff_sub,coeff_sub,weight_coeff,weight_coeff,mul_sub]

theorem weight_three (r : K → K) (f : K[X]) : weight r (3*f) = 3*weight r f := by
  ext i
  rw [weight_coeff,coeff_ofNat_mul,coeff_ofNat_mul,weight_coeff]
  ring

namespace Units3
variable [CharZero K] (s : Units3 K)

omit [CharZero K] in
theorem first_mul (m t : K) (f g : K[X]) :
    weight (s.e1 (m+t)) (f*g) =
      weight (s.e1 m) f*g+f*weight (s.e1 t) g := by
  ext k
  simp only [weight_coeff,coeff_mul,coeff_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  unfold e1 l1
  ring

theorem second_mul (m t : K) (f g : K[X]) :
    weight (s.e2 (m+t)) (f*g) =
      weight (s.e2 m) f*g+weight (s.e1 m) f*weight (s.e1 t) g+f*weight (s.e2 t) g := by
  ext k
  simp only [weight_coeff,coeff_mul,coeff_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  unfold e2 e1 l1 l2
  ring

set_option maxHeartbeats 750000 in
theorem third_mul (m t : K) (f g : K[X]) :
    weight (s.e3 (m+t)) (f*g) =
      weight (s.e3 m) f*g+weight (s.e2 m) f*weight (s.e1 t) g+
        weight (s.e1 m) f*weight (s.e2 t) g+f*weight (s.e3 t) g := by
  ext k
  simp only [weight_coeff,coeff_mul,coeff_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  unfold e3 e2 e1 l1 l2 l3
  ring

omit [CharZero K] in
theorem mix_mul (m t : K) (f g : K[X]) :
    weight (s.mix (m+t)) (f*g) =
      weight (s.e1 m) f*g+f*weight (s.mix t) g := by
  ext k
  simp only [weight_coeff,coeff_mul,coeff_add,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,Nat.cast_add]
  unfold mix e1 l1
  ring

omit [CharZero K] in
theorem first_cube (y : K[X]) :
    weight (s.e1 3) (y^3) = 3*y^2*weight (s.e1 1) y := by
  rw [show (3:K) = (1+1)+1 by norm_num,pow_succ,s.first_mul,pow_two,s.first_mul]
  ring

theorem second_cube (y : K[X]) :
    weight (s.e2 3) (y^3) = 3*y^2*weight (s.e2 1) y+3*y*(weight (s.e1 1) y)^2 := by
  rw [show (3:K) = (1+1)+1 by norm_num,pow_succ,s.second_mul,pow_two,s.second_mul,s.first_mul]
  ring

theorem third_cube (y : K[X]) :
    weight (s.e3 3) (y^3) = 3*y^2*weight (s.e3 1) y+
      6*y*weight (s.e1 1) y*weight (s.e2 1) y+(weight (s.e1 1) y)^3 := by
  rw [show (3:K) = (1+1)+1 by norm_num,pow_succ,s.third_mul,pow_two,s.third_mul,
    s.second_mul,s.first_mul]
  ring

omit [CharZero K] in
theorem mix_cube (y z : K[X]) :
    weight (s.mix 3) (3*y^2*z) = 3*y^2*weight (s.mix 1) z+6*y*weight (s.e1 1) y*z := by
  rw [mul_assoc,weight_three,show (3:K) = (1+1)+1 by norm_num,s.mix_mul,pow_two,s.first_mul]
  ring

end Units3

end J2.TwentyFour396
