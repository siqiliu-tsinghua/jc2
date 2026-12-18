module

public import J2.Integral364.Lift
public import J2.Good.Orders

/-! # Differential identities for the normalized difference of powers -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

structure Primitive (A B E : K[X]) : Prop where
  first : 4*derivative A*E-A*derivative E = B^2
  second : 3*derivative B*E-B*derivative E = A^3

theorem Primitive.translate (h : Primitive A B E) (z : K) :
    Primitive (taylor z A) (taylor z B) (taylor z E) := by
  have ht (f : K[X]) : taylorAlgHom z (derivative f) = derivative (taylorAlgHom z f) := by
    change taylor z (derivative f) = derivative (taylor z f)
    simp [taylor_apply,derivative_comp]
  change Primitive (taylorAlgHom z A) (taylorAlgHom z B) (taylorAlgHom z E)
  constructor
  · simpa only [map_sub,map_mul,map_ofNat,ht,map_pow] using congrArg (taylorAlgHom z) h.first
  simpa only [map_sub,map_mul,map_ofNat,ht,map_pow] using congrArg (taylorAlgHom z) h.second

theorem Primitive.nonzero (h : Primitive A B E) (hb : B ≠ 0) : E ≠ 0 := by
  rintro rfl
  exact pow_ne_zero 2 hb (by simpa using h.first.symm)

theorem Primitive.of_power (ha : A^4-B^3 = C J*E) (hj : J ≠ 0)
    (hw : 3*A*derivative B-4*derivative A*B = C J) : Primitive A B E := by
  have hp := congrArg derivative ha
  norm_num [derivative_mul,derivative_pow,map_ofNat] at hp
  constructor
  · apply mul_left_cancel₀ (C_ne_zero.mpr hj)
    linear_combination -4*derivative A*ha+A*hp+B^2*hw
  apply mul_left_cancel₀ (C_ne_zero.mpr hj)
  linear_combination -3*derivative B*ha+B*hp+A^3*hw

end J2.Integral364
