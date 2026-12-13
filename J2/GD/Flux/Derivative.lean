module

public import J2.GD.Flux.Lift
public import J2.Quintic.Shift

/-! # Logarithmic differentiation at finite precision -/

@[expose] public section
noncomputable section
namespace J2.GD
open MvPolynomial

variable {K : Type*} [Field K] {E t r n : ℕ} {P S : Plane K} {f : Polynomial K}

theorem x_dvd_euler (h : x K^n ∣ P) : x K^n ∣ x K*pderiv 0 P := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨(n:Plane K)*Q+x K*pderiv 0 Q,?_⟩
  rw [pderiv_mul,mul_add,← mul_assoc,scaled_diff_pow,pderiv_X_self]
  ring

theorem x_dvd_dy (h : x K^n ∣ P) : x K^n ∣ pderiv 1 P := by
  obtain ⟨Q,rfl⟩ := h
  rw [pderiv_mul,pderiv_pow,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),mul_zero,
    zero_mul,zero_add]
  exact dvd_mul_right _ _

namespace InverseJet
variable (h : InverseJet E t r n P S f)
include h

theorem along_x (hf : f ≠ 0) :
    x K^n ∣ x K*((E:Plane K)*P*pderiv 0 S+S*pderiv 0 P) := by
  have hd := x_dvd_euler h.exact_mod
  rw [map_sub,pderiv_pow (f := vertical f),vertical_dx,mul_zero,sub_zero] at hd
  apply x_pow_cancel (show border (S^E) ≠ 0 by rw [map_pow,h.base]; exact pow_ne_zero _ (pow_ne_zero _ hf))
  have he : S^E*(x K*(E*P*pderiv 0 S+S*pderiv 0 P)) = S*(x K*pderiv 0 (S^E*P)) := by
    rw [pderiv_mul]
    linear_combination -x K*P*scaled_diff_pow S 0 E
  rw [he]
  exact hd.mul_left _

theorem along_y (hf : f ≠ 0) :
    x K^n ∣ vertical f*((E:Plane K)*P*pderiv 1 S+S*pderiv 1 P) -
      (↑(t*E+r:ℕ):Plane K)*vertical (Polynomial.derivative f)*S*P := by
  let D : Plane K := ↑(t*E+r:ℕ)
  let V := vertical f
  have hd := (x_dvd_dy h.exact_mod).mul_left V
  have hh := h.exact_mod.mul_left (D * pderiv 1 V)
  have hu : x K^n ∣ V*pderiv 1 (S^E*P) - D*pderiv 1 V*(S^E*P) := by
    have ht := hd.sub hh
    rw [map_sub] at ht
    convert ht using 1
    unfold D V
    linear_combination scaled_diff_pow (vertical f) 1 (t*E+r)
  apply x_pow_cancel (show border (S^E) ≠ 0 by rw [map_pow,h.base]; exact pow_ne_zero _ (pow_ne_zero _ hf))
  rw [← vertical_dy]
  convert hu.mul_left S using 1
  rw [pderiv_mul]
  unfold D V
  linear_combination -vertical f*P*scaled_diff_pow S 1 E

theorem first (hf : f ≠ 0) (hn : 1 < n) :
    (E:Polynomial K)*f^r*coeffX S 1 + f^t*coeffX P 1 = 0 := by
  have hh := coeffX_vanish (h.along_x hf) hn
  rw [← pow_one (x K),coeffX_pad _ 1 0,coeffX_zero,map_add,
    map_mul,map_mul,map_mul,map_natCast,h.origin,h.base,border_dx,border_dx] at hh
  exact hh

end InverseJet
end J2.GD
