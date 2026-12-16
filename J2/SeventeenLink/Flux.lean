module

public import J2.SeventeenLink.Width
public import J2.GD.Flux.LightOrder

/-! # Transporting the zero flux to a critical light root -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

open GD
variable {E R₀ : ℕ}

theorem horizontal (h : Bound (dir 1 1) U (m:ℤ))
    (hz : zoom 1 1 U = x K^n*P) (he : m = n+k) : Bound (axis 0) P (k:ℤ) := by
  have ha : Bound (axis 0) (zoom 1 1 U) (m:ℤ) := by
    rw [zoom,pow_one]
    exact h.subst (bound_x _ (axis 0)) ((bound_x _ (axis 0)).mul (bound_y _ (axis 0)))
  rw [hz] at ha
  exact ha.unpad_x.mono (by omega)

theorem zero_flux (hp : Bound (axis 0) P (E:ℤ)) (hq : Bound (axis 0) Q (R₀:ℤ)) :
    fluxRow E R₀ P Q = 0 := by
  have hh : Bound (axis 0) (J2.radial R₀ Q) (R₀-1:ℤ) := by
    apply bound_of_coeffX
    intro i hi
    rw [coeffX_radial]
    by_cases he : i = R₀
    · rw [he,Int.cast_natCast,sub_self,zero_mul]
    rw [hq.coeffX_zero (by omega),mul_zero]
  exact (hp.mul hh).coeffX_zero (by omega)

theorem Gap.flux (h : Gap 27 1 21 27 3 U V P Q) : fluxRow 12 18 P Q = 0 :=
  zero_flux (horizontal (m := 54) h.left h.first rfl)
    (horizontal (m := 81) h.right h.second rfl)

variable [CharZero K]

theorem constant_flux (hj : localJac E R₀ P Q = MvPolynomial.C J*x K^n)
    (hn : n < E+R₀) (hf : (fluxRow E R₀ P Q).eval 0 = 0) :
    fluxRow E R₀ P Q = 0 := by
  have hd := flux_derivative E R₀ P Q
  rw [hj,mul_comm,← vertical_C,coeffX_x_vertical,ite_eq_right hn.ne',neg_zero] at hd
  rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd),coeff_zero_eq_eval_zero,hf,map_zero]

variable [IsAlgClosed K]

/-- At the critical exponent the unique root is fixed by the constant
of integration in the flux. Zero initial flux fixes it at zero. -/
theorem fixed (hp : (border P).natDegree = 4)
    (hj : localJac E R₀ P Q = MvPolynomial.C J*x K^(E+R₀))
    (hn : J ≠ 0) (hf : (fluxRow E R₀ P Q).eval 0 = 0) :
    (border P).rootMultiplicity 0 = 4 := by
  have ht : border P ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hp; contradiction
  obtain ⟨z,hz⟩ := full_at_zero (by omega) hj hn
  rw [hp] at hz
  have hv := flux_at_zero (row_center_starts ht hz) (by decide)
    (E := E) (F := R₀) (Q := center z Q)
    (center_dvd (by rw [hj]; exact dvd_mul_left _ _) z)
  rw [flux_center,eval_comp,eval_add,eval_X,eval_C,zero_add] at hv
  have hd := flux_derivative E R₀ P Q
  rw [hj,mul_comm,← vertical_C,coeffX_x_vertical,ite_eq_left rfl] at hd
  have hh : derivative (fluxRow E R₀ P Q+C J*X) = 0 := by
    rw [map_add,hd,derivative_C_mul,derivative_X,mul_one,neg_add_cancel]
  have he := congrArg (eval z) (eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hh))
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_X,eval_C,eval_C,
    eval_add,eval_mul,eval_X,hv,hf,mul_zero,zero_add,zero_add] at he
  exact ((mul_eq_zero.mp he).resolve_left hn) ▸ hz

end J2.SeventeenLink
