module

public import J2.ThreeNinetyOne.Eleven.Deep
public import J2.GD.Positive.Theta

/-! # The four highest layers of the inverted bracket -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

def pair (i j : ℕ) (f g : K[X]) :=
  (24*f-GD.radial f)*(j*g)-(i*f)*(30*g-GD.radial g)

namespace Model4
variable (h : Model4 A B β z J)
include h

theorem axes : Bound (axis 1) A 4 ∧ Bound (axis 1) B 5 := by
  have he : axis 1 = dir 0 1 := by funext i; fin_cases i <;> rfl
  rw [he]
  exact ⟨h.p,h.q⟩

theorem sizes (hi : i ≤ 4) :
    (slice A (4-i)).natDegree ≤ 22+i ∧ (slice B (5-i)).natDegree ≤ 27+i :=
  ⟨h.left.slice_degree (by norm_num; omega),h.right.slice_degree (by norm_num; omega)⟩

theorem layers :
    let f := slice A 4
    let g := slice B 5
    let a := slice A 3
    let b := slice B 4
    let p := slice A 2
    let q := slice B 3
    let t := slice A 1
    let s := slice B 2
    GD.theta 5 4 f g = C (-J)*X^49 ∧
    pair 3 5 a g + pair 4 4 f b = 0 ∧
    pair 2 5 p g + pair 3 4 a b + pair 4 3 f q = C (-4*J*z)*X^51 ∧
    pair 1 5 t g + pair 2 4 p b + pair 3 3 a q + pair 4 2 f s = 0 := by
  have hu (j : ℕ) (hj : 4 < (j:ℤ)) := h.axes.1.slice_zero hj
  have hv (j : ℕ) (hj : 5 < (j:ℤ)) := h.axes.2.slice_zero hj
  have he := h.equation
  rw [show MvPolynomial.C J*x K^49*(y K^2-MvPolynomial.C z*x K^2)^4 =
    MvPolynomial.C J*(x K^49*y K^8) +
    MvPolynomial.C (-4*J*z)*(x K^51*y K^6) +
    MvPolynomial.C (6*J*z^2)*(x K^53*y K^4) +
    MvPolynomial.C (-4*J*z^3)*(x K^55*y K^2) +
    MvPolynomial.C (J*z^4)*(x K^57*y K^0) by
    simp only [map_mul,map_pow,map_ofNat,map_neg]; ring] at he
  refine ⟨?_,?_,?_,?_⟩
  · have hd := congrArg (fun U => slice U 8) he
    simp only [slice_add,slice_scale,slice_xy] at hd
    norm_num [slice_bracket,Finset.sum_range_succ,
      hu 5 (by decide),hu 6 (by decide),hu 7 (by decide),hu 8 (by decide),hu 9 (by decide),
      hv 6 (by decide),hv 7 (by decide),hv 8 (by decide),hv 9 (by decide)] at hd
    norm_num [GD.theta,GD.radial]
    linear_combination -hd
  · have hd := congrArg (fun U => slice U 7) he
    simp only [slice_add,slice_scale,slice_xy] at hd
    norm_num [slice_bracket,Finset.sum_range_succ,
      hu 5 (by decide),hu 6 (by decide),hu 7 (by decide),hu 8 (by decide),
      hv 6 (by decide),hv 7 (by decide),hv 8 (by decide)] at hd
    norm_num [pair,GD.radial]
    linear_combination hd
  · have hd := congrArg (fun U => slice U 6) he
    simp only [slice_add,slice_scale,slice_xy] at hd
    norm_num [slice_bracket,Finset.sum_range_succ,
      hu 5 (by decide),hu 6 (by decide),hu 7 (by decide),
      hv 6 (by decide),hv 7 (by decide)] at hd
    norm_num [pair,GD.radial]
    linear_combination hd
  · have hd := congrArg (fun U => slice U 5) he
    simp only [slice_add,slice_scale,slice_xy] at hd
    norm_num [slice_bracket,Finset.sum_range_succ,
      hu 5 (by decide),hu 6 (by decide),hv 6 (by decide)] at hd
    norm_num [pair,GD.radial]
    linear_combination hd
end Model4

end J2.ThreeNinetyOne.Eleven
