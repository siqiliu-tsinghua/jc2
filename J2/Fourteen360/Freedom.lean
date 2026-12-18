module

public import J2.Fourteen360.Target

/-! # Removing the free multiple of the sextic -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

private def extra (b a : K) (P : Plane K) := C a*(x K^6*(x K+C b)^2*P)

private theorem extra_entry (b a : K) (P : Plane K) :
    entry (extra b a P) 6 6 = a*(b^2*entry P 0 6) ∧ entry (extra b a P) 0 10 = 0 := by
  let u := Polynomial.X^6*(Polynomial.X+Polynomial.C b)^2
  have hu : x K^6*(x K+C b)^2 = along u := by simp [u]
  rw [extra,entry_scale,entry_scale,hu,← slice_coeff,← slice_coeff,← slice_coeff,slice_along_mul,
    slice_along_mul]
  unfold u
  rw [mul_assoc,mul_assoc,Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

private theorem extra_bracket (b a : K) (P Q : Plane K) :
    bracket b P (Q+extra b a P) = bracket b P Q := by
  simp [bracket,extra,localJac,radial,x]
  ring

theorem remove_extra {b e : K} (h : Terminal 3 P) (g : Terminal 5 Q)
    (hj : bracket b P Q = target b e J) (hb : b ≠ 0) :
    ∃ Q', Terminal 5 Q' ∧ bracket b P Q' = target b e J ∧ entry Q' 6 6 = 0 := by
  let a := -entry Q 6 6/(b^2*entry P 0 6)
  obtain ⟨he,hz⟩ := extra_entry b a P
  refine ⟨Q+extra b a P,⟨g.upper.add ?_,g.lower.add ?_,?_⟩,
    (extra_bracket _ _ _ _).trans hj,?_⟩
  · have hx := bound_x K (dir 1 6)
    have ht := hx.add ((bound_C _ b).mono (by decide))
    exact ((((hx.pow 6).mul (ht.pow 2)).mul h.upper).C_mul _).mono (by decide)
  · have hx := bound_x K (inward 5 1)
    exact ((((hx.pow 6).mul (nonpos ((x K+C b)^2) 5 1)).mul h.lower).C_mul _).mono (by decide)
  · change entry _ 0 10 ≠ 0
    rw [entry_add,hz,add_zero]
    exact g.nz
  rw [entry_add,he,show a*(b^2*entry P 0 6) = -entry Q 6 6 from
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hb) h.nz),add_neg_cancel]

end J2.Fourteen360
