module

public import J2.Twisted.Center

/-! # The degree condition for a homogeneous term of a fractional power

A simple zero of h forces every surviving coefficient to have an integral
order. The proof reads just the last row of the bracket.
-/

@[expose] public section
noncomputable section
namespace J2.Twisted

variable {K : Type*} [Field K] {P Q : Plane K} {n d k : ℕ} {h f : Polynomial K}
    {u E F : ℤ}

open MvPolynomial in
theorem jac_at (hp : MonicY P d) (hq : Bound (axis 1) Q n) (hd : 1 ≤ d+n) :
    slice (jac P Q) (d+n-1) = -(d:Polynomial K)*Polynomial.derivative (slice Q n) := by
  have ht := hp.euler_at hq 0 0 hd
  have he : localJac 0 0 P Q = x K*(0-jac P Q) := by
    simp only [localJac,radial,Int.cast_zero,jac]
    ring
  rw [he,slice_x_mul,slice_sub,slice_zero] at ht
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := K))
  simp only [eulerOp] at ht
  push_cast at ht
  linear_combination -ht

theorem br_at (hp : MonicY P d) (hq : Bound (axis 1) Q n) (hd : 1 ≤ d+n) (E F : ℤ)
    (h : Polynomial K) :
    slice (br h E F P Q) (d+n-1) =
      (d:Polynomial K)*h*Polynomial.derivative (slice Q n) -
        ((F*d-E*n:ℤ):Polynomial K)*slice Q n*Polynomial.derivative h := by
  rw [bracket,slice_add,slice_along_mul,slice_along_mul,hp.euler_at hq E F hd,
    jac_at hp hq hd,eulerOp]
  push_cast
  ring

theorem rel (hp : MonicY P d) (hq : Bound (axis 1) Q n) (hd : 1 ≤ d+n)
    (hb : Bound (axis 1) (br h E F P Q) u) (hu : u < (d:ℤ)+n-1) :
    RowRel d (F*d-E*n) h (slice Q n) := by
  have he := hb.slice_zero (j := d+n-1) (by omega)
  rw [br_at hp hq hd,sub_eq_zero] at he
  rw [RowRel,Int.cast_natCast]
  exact he

def Simple (h : Polynomial K) := ∃ z : K, h.rootMultiplicity z = 1

theorem simple_X : Simple (Polynomial.X : Polynomial K) := by
  exact ⟨0,simple_order (by simp) (by simp)⟩

theorem simple_quad [CharZero K] : Simple (quad K) := by
  exact ⟨1,simple_order (by simp [quad]) (by norm_num [quad,Polynomial.derivative_pow])⟩

theorem Simple.ne (hs : Simple h) : h ≠ 0 := by
  obtain ⟨z,hz⟩ := hs
  rintro rfl
  simp at hz

variable [CharZero K]

theorem Simple.resonance (hs : Simple h) (hd : 0 < d)
    (hr : RowRel d u h f) (hf : f ≠ 0) :
    ∃ (k : ℕ) (c : K), u = d*(k:ℤ) ∧ f = Polynomial.C c * h^k := by
  obtain ⟨z,hz⟩ := hs
  have hh : h ≠ 0 := Simple.ne ⟨z,hz⟩
  have ht := hr.orders (by omega) hh hf (lt_of_lt_of_le (by rw [hz]; decide)
    (order_le_degree _ z)) z
  rw [hz,Nat.cast_one,mul_one] at ht
  have he : RowRel d u h (h^(f.rootMultiplicity z)) := by
    rw [← ht,mul_comm]
    exact (show RowRel d d h h from rfl).pow _
  obtain ⟨c,_,hc⟩ := hr.unique he (by omega) hh hf (pow_ne_zero _ hh)
  exact ⟨_,c,ht.symm,hc⟩

theorem Simple.nonresonant (hs : Simple h) (hd : 0 < d)
    (hr : RowRel d u h f) (hu : ¬(d:ℤ) ∣ u) : f = 0 := by
  by_contra hn
  obtain ⟨k,_,he,_⟩ := hs.resonance hd hr hn
  exact hu ⟨_,he⟩

end J2.Twisted
