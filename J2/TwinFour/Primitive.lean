module

public import J2.TwinFour.Equation

/-! # Explicit primitives for the first two rows of the corrected polynomial -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] {P Q H T U V W R A B L M N : Plane K}
    {z w α β a b s t u v c d e l p q r J : K} {f g h F G D : K[X]} {i j k m n : ℕ}

/-- The leading primitive, scaled by minus 190 times the sixth power of the root. -/
def principal (a : K) : K[X] :=
  (X^2*(X^2-C (a^2))^5)*(C 81*X^4-C (171*a^2)*X^2+C (95*a^4))

/-- The variation has a further factor of three in its normalization. -/
def variation (a t u : K) : K[X] :=
  (X*(X^2-C (a^2))^4)*(C (273*u+1026*t)*X^6-C ((824*u+6192*t)*a^2)*X^4+
    C ((836*u+9576*t)*a^4)*X^2-C ((285*u+4560*t)*a^6))

theorem principal_top (a : K) : (principal a).coeff 16 = 81 := by
  let f := X^2*(X^2-C (a^2))^5
  have hh := monic_X_pow_sub_C (a^2) (by decide : (2:ℕ) ≠ 0)
  have hm : f.Monic := (monic_X_pow _).mul (hh.pow 5)
  have hd : f.natDegree = 12 := by
    rw [show f = _ from rfl,(monic_X_pow _).natDegree_mul (hh.pow 5),
      natDegree_X_pow,natDegree_pow,natDegree_X_pow_sub_C]
  change (f*_).coeff (12+4) = _
  rw [coeff_mul_add_eq_of_natDegree_le (dg := 4) hd.le,← hd,coeff_natDegree,hm.leadingCoeff]
  · simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
    norm_num
  apply natDegree_add_le_of_degree_le _ (by rw [natDegree_C];decide)
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
    ((natDegree_C_mul_X_pow_le _ _).trans (by decide)))

theorem variation_top (a t u : K) : (variation a t u).coeff 15 = 3*(91*u+342*t) := by
  have hd := (parent_degree a).2
  change (parent a*_).coeff (9+6) = _
  rw [coeff_mul_add_eq_of_natDegree_le (dg := 6) hd.le,← hd,coeff_natDegree,
    (parent_degree a).1.leadingCoeff]
  · simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
    norm_num
    ring
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_C];decide))
  refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
  exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
    ((natDegree_C_mul_X_pow_le _ _).trans (by decide)))

set_option maxHeartbeats 1200000 in
theorem principal_eq (a : K) :
    16*derivative (parent a)*principal a-9*parent a*derivative (principal a) =
      C (190*a^6)*parent a^2 := by
  rw [parent_derivative]
  norm_num [principal,parent,derivative_mul,derivative_pow,map_ofNat]
  ring

set_option maxHeartbeats 1600000 in
theorem variation_eq (a t u : K) :
    15*derivative (parent a)*variation a t u-9*parent a*derivative (variation a t u)+
      3*(8*derivative (tangent a t u)*principal a-4*tangent a t u*derivative (principal a)) =
        3*C (190*a^6)*parent a*tangent a t u := by
  rw [parent_derivative]
  norm_num [variation,tangent,principal,parent,derivative_mul,derivative_pow,map_ofNat]
  ring

variable [CharZero K]

theorem no_kernel {m : ℤ} (ha : a ≠ 0) (hm : m = 16 ∨ m = 15)
    (h : RowRel 9 m (parent a) f) : f = 0 := by
  by_contra hne
  have he := h.orders (by decide) (parent_degree a).1.ne_zero hne
    (by rw [(parent_degree a).2];decide) 0
  rw [parent_origin ha] at he
  omega

theorem Equations.lead (ha : a ≠ 0)
    (e : Equations (parent a) (tangent a t u) F G c) :
    C (190*a^6)*F+C c*principal a = 0 := by
  apply no_kernel ha (.inl rfl)
  norm_num only [RowRel,map_add,derivative_mul,derivative_C,zero_mul,zero_add,Int.cast_ofNat]
  linear_combination C (190*a^6)*e.head - C c*principal_eq a

theorem Equations.next (ha : a ≠ 0)
    (e : Equations (parent a) (tangent a t u) F G c) :
    3*C (190*a^6)*G+C c*variation a t u = 0 := by
  have hh := e.lead ha
  have hd := congrArg derivative hh
  rw [map_zero,map_add,derivative_mul,derivative_mul,derivative_C,derivative_C,zero_mul,
    zero_mul,zero_add,zero_add] at hd
  apply no_kernel ha (.inr rfl)
  rw [RowRel,map_add,derivative_mul,derivative_mul,derivative_mul,derivative_C,derivative_C]
  norm_num only [Int.cast_ofNat,map_ofNat,derivative_ofNat]
  linear_combination 3*C (190*a^6)*e.line - C c*variation_eq a t u +
    24*derivative (tangent a t u)*hh - 12*tangent a t u*hd

theorem Equations.ratio (ha : a ≠ 0)
    (e : Equations (parent a) (tangent a t u) F G c) :
    81*G.coeff 15 = (91*u+342*t)*F.coeff 16 := by
  have hh := congrArg (fun p : K[X] => p.coeff 16) (e.lead ha)
  have hn := congrArg (fun p : K[X] => p.coeff 15) (e.next ha)
  rw [mul_assoc (3:K[X]),show (3:K[X]) = C 3 by rw [map_ofNat]] at hn
  simp only [coeff_add,coeff_C_mul,coeff_zero,principal_top,variation_top] at hh hn
  apply mul_left_cancel₀ (show 3*(190*a^6) ≠ 0 from
    mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)))
  linear_combination 81*hn-3*(91*u+342*t)*hh

end J2.TwinFour
