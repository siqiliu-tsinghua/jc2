module

public import J2.GD.Flux.Multiples
public import J2.GD.Flux.Cancel

/-! # The first correction from any power of a finite inverse root -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {E F d t r n l m : ℕ} {P Q S : Plane K}
    {f p : K[X]} {J : K}

theorem InverseJet.first_pow (h : InverseJet E t r n P S f)
    (hf : f ≠ 0) (hl : l+1 < n)
    (he : (↑(l+1:ℕ):ℤ) = (↑(d*E:ℕ):ℤ)-↑(d*m:ℕ)+F)
    (hj : localJac (↑(d*E:ℕ)) F P Q = MvPolynomial.C J*x K^l) :
    ∃ W : K[X],
      E*f^r*((E:K[X])*f*derivative W -
        (↑(m*t*E+m*r:ℕ):K[X])*derivative f*W) =
      m*((E:K[X])-m)*C J*f^(m*t+1)*coeffX P 1 := by
  obtain ⟨W,hw⟩ := h.extract_pow hf hl he Q
  rw [hj,mul_left_comm (S^m),mul_comm _ (x K^l),← vertical_C,coeffX_vertical_mul,coeffX_pad,
    show m*(t*E+r) = m*t*E+m*r by ring] at hw
  have hs : (E:K[X])*f^r*coeffX (S^m) 1 + m*f^(m*t)*coeffX P 1 = 0 := by
    have hh := congrArg border (scaled_diff_pow S 0 m)
    rw [map_mul,map_mul,map_mul,map_natCast,map_pow border,h.base,← pow_mul,mul_comm t m,
      border_dx,border_dx] at hh
    apply mul_left_cancel₀ (pow_ne_zero t hf)
    linear_combination (E:K[X])*f^r*hh+m*f^(m*t)*h.first hf (by omega)
  refine ⟨W,?_⟩
  rw [pow_succ f (m*t)]
  linear_combination -(E:K[X])*f^r*hw - ((E:K[X])-m)*C J*f*hs

theorem FirstOrder.raise (h : FirstOrder f p r) (hf : f ≠ 0) (hm : 0 < m) :
    FirstOrder f (f^(m*r-r)*p) (m*r) := by
  intro z
  have hr := Nat.le_mul_of_pos_left r hm
  rw [mul_left_comm,show m*r*f.rootMultiplicity z =
    (m*r-r)*f.rootMultiplicity z + r*f.rootMultiplicity z by
      rw [← add_mul,Nat.sub_add_cancel hr],pow_add]
  apply mul_dvd_mul _ (h z)
  rw [← order_pow hf]
  exact pow_rootMultiplicity_dvd _ _

/-- If every root loses at most one power in row one, the primitive
    after denominator cancellation is polynomial even at a multiple root. -/
theorem power_first [CharZero K] [IsAlgClosed K]
    (he : 1 < E) (hr : 0 < r) (hm : 0 < m) (hne : E ≠ m)
    (hl : (↑(l+1:ℕ):ℤ) = (↑(d*E:ℕ):ℤ)-↑(d*m:ℕ)+F)
    (hf : f ≠ 0) (hb : border P = f^r) (hp : FirstOrder f (coeffX P 1) r)
    (hn : J ≠ 0) (hj : localJac (↑(d*E:ℕ)) F P Q = MvPolynomial.C J*x K^l) :
    ∃ U, coeffX P 1 = f^(r-1)*((E:K[X])*f*derivative U-
      (↑(m*r:ℕ):K[X])*derivative f*U) := by
  obtain ⟨t,S,_,hi⟩ := inverseJet (by omega : 0 < E) hb (l+1)
  obtain ⟨W,hw⟩ := hi.first_pow hf (Nat.lt_succ_self _) hl hj
  let v := m*((E:K)-m)*J
  have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (sub_ne_zero.mpr (by exact_mod_cast hne))) hn
  let a := ((E:K)-1)*E/v
  have ha : C a*(m*((E:K[X])-m)*C J) = ((E:K[X])-1)*C (E:K) := by
    have hh := congrArg C (show a*v = ((E:K)-1)*E from div_mul_cancel₀ _ hv)
    simpa only [v,map_mul,map_sub,map_natCast,map_one] using hh
  have ht : (E:K[X])*f^(m*r)*((E:K[X])*f*derivative (C a*W) -
      (↑(m*t*E+m*r:ℕ):K[X])*derivative f*(C a*W)) =
      ((E:K[X])-1)*C (E:K)*f^(m*t+1)*(f^(m*r-r)*coeffX P 1) := by
    rw [derivative_C_mul,← ha]
    conv_lhs => rw [show f^(m*r) = f^(m*r-r)*f^r by
      rw [← pow_add,Nat.sub_add_cancel (Nat.le_mul_of_pos_left r hm)]]
    linear_combination C a*f^(m*r-r)*hw
  obtain ⟨U,hu⟩ := primitive_clear hf (by omega : 0 < E) (Nat.mul_pos hm hr)
    (hp.raise hf hm) ht
  let c := ((E:K)-1)⁻¹
  have hc : C c*((E:K[X])-1) = 1 := by
    have ha : (E:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he.ne')
    simpa using congrArg C (inv_mul_cancel₀ ha)
  refine ⟨C c*U,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : E ≠ 0) : (E:K[X]) ≠ 0)
    (pow_ne_zero (m*r-r) hf))
  rw [derivative_C_mul]
  rw [show m*r-1 = (m*r-r)+(r-1) by have := Nat.le_mul_of_pos_left r hm; omega,
    pow_add f,map_natCast] at hu
  linear_combination -C c*hu - (E:K[X])*f^(m*r-r)*coeffX P 1*hc

end J2.GD
