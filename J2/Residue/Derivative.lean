module

public import J2.Residue.Infinity

/-! # Differentiating a rational residue with a variable leading coefficient -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q R S U V : Plane K} {A B : Polynomial K} {m : ℕ}

def quotientDiff (i : Fin 2) (P U : Plane K) :=
  pderiv i U*P-U*pderiv i P

theorem quotientDiff_cross (P U : Plane K) :
    quotientDiff 0 P (U*pderiv 1 P) - quotientDiff 1 P (U*pderiv 0 P) =
      -jac P U*P := by
  simp only [quotientDiff,pderiv_mul,jac]
  rw [pderiv_comm 0 1]
  ring

theorem Fraction.differential (h : Fraction P U m A R) (i : Fin 2) :
    ∃ L, along (A^2)*quotientDiff i P U = P*P*L +
      (along A*quotientDiff i P R-pderiv i (along A)*(R*P)) := by
  obtain ⟨T,ht⟩ := h.data
  have hd := congrArg (pderiv i) ht
  simp only [pderiv_mul,map_add] at hd
  refine ⟨along A*pderiv i T-pderiv i (along A)*T,?_⟩
  rw [map_pow,quotientDiff,quotientDiff]
  linear_combination (along A*P)*hd - (along A*pderiv i P+pderiv i (along A)*P)*ht

theorem Fraction.dx (h : Fraction P U m A R) (hp : Bound (axis 1) P m) (hm : 0 < m) :
    ∃ S, Fraction (P*P) (quotientDiff 0 P U) (m+m) (A^2) S ∧
      slice S (m+m-1) =
        Polynomial.derivative (slice R (m-1))*(A*slice P m) -
          slice R (m-1)*Polynomial.derivative (A*slice P m) := by
  have hr : Bound (axis 1) R (↑(m-1:ℕ)) := h.low.mono (by omega)
  have hr' : Bound (axis 1) (pderiv 0 R) (↑(m-1:ℕ)) := by
    simpa only [show axis 1 0 = 0 from rfl,sub_zero] using hr.partial 0
  have hp' : Bound (axis 1) (pderiv 0 P) m := by
    simpa only [show axis 1 0 = 0 from rfl,sub_zero] using hp.partial 0
  have he := h.differential 0
  rw [along_dx] at he
  refine ⟨_,⟨?_,he⟩,?_⟩
  · exact ((along_bound A).mul ((hr'.mul hp).sub (hr.mul hp'))).sub
      ((along_bound _).mul (hr.mul hp)) |>.mono (by omega)
  rw [show m+m-1=m-1+m by omega,slice_sub,slice_along_mul,slice_along_mul,
    quotientDiff,slice_sub,hr'.slice_mul hp,hr.slice_mul hp',hr.slice_mul hp,
    slice_dx,slice_dx,Polynomial.derivative_mul]
  ring

theorem Fraction.dy (h : Fraction P U m A R) (hp : Bound (axis 1) P m) (hm : 0 < m) :
    ∃ S, Fraction (P*P) (quotientDiff 1 P U) (m+m) (A^2) S ∧
      slice S (m+m-1) = 0 := by
  have he := h.differential 1
  rw [along_dy,zero_mul,sub_zero] at he
  have hl : Bound (axis 1) (quotientDiff 1 P R) (↑(m+m:ℕ)-2:ℤ) := by
    exact (((h.low.partial 1).mul hp).sub ((h.low.mul (hp.partial 1)).mono (by omega))).mono
      (by rw [axis_self]; omega)
  refine ⟨_,⟨((along_bound _).mul hl).mono (by omega),he⟩,?_⟩
  rw [slice_along_mul,hl.slice_zero (by omega),mul_zero]

theorem Fraction.difference (h : Fraction P U m A R) (g : Fraction P V m B S) :
    Fraction P (U-V) m (A*B) (along B*R-along A*S) := by
  obtain ⟨L,hl⟩ := h.data
  obtain ⟨T,ht⟩ := g.data
  refine ⟨(((along_bound B).mul h.low).sub ((along_bound A).mul g.low)).mono (by omega),
    along B*L-along A*T,?_⟩
  rw [map_mul]
  linear_combination along B*hl - along A*ht

theorem Fraction.raise (h : Fraction P Q m A R) (hp : Bound (axis 1) P m) :
    Fraction (P*P) (Q*P) (m+m) A (R*P) := by
  obtain ⟨L,hl⟩ := h.data
  refine ⟨(h.low.mul hp).mono (by omega),L,?_⟩
  linear_combination P*hl

theorem Fraction.trace_eq (h : Fraction P Q m A R) (hp : Top (axis 1) P m)
    (hm : 0 < m) {c : K} (hj : -jac P U = C c*Q)
    (hx : Fraction P (U*pderiv 1 P) m B S)
    {D : Polynomial K} {T : Plane K} (hy : Fraction P (U*pderiv 0 P) m D T) (hd : D ≠ 0) :
    Polynomial.C c*B^2*slice R (m-1)*slice P m =
      A*(Polynomial.derivative (slice S (m-1))*(B*slice P m) -
        slice S (m-1)*Polynomial.derivative (B*slice P m)) := by
  obtain ⟨W,hw,h₁⟩ := hx.dx hp.bound hm
  obtain ⟨Z,hz,h₂⟩ := hy.dy hp.bound hm
  have hg := hw.difference hz
  rw [quotientDiff_cross,hj,mul_assoc (C c)] at hg
  have ht : Top (axis 1) (P*P) (↑(m+m:ℕ)) := by rw [Nat.cast_add]; exact hp.mul hp
  have hh := (h.raise hp.bound).cross (a := 1) (b := c) (by rwa [map_one,one_mul]) ht
    (D := B^2*D^2) (S := along (D^2)*W-along (B^2)*Z)
  have hr : Bound (axis 1) R (↑(m-1:ℕ)) := h.low.mono (by omega)
  rw [slice_sub,slice_along_mul,slice_along_mul,h₁,h₂,
    show slice (R*P) (m+m-1) = slice R (m-1)*slice P m from
      by rw [show m+m-1=m-1+m by omega,hr.slice_mul hp.bound]] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination hh

/-- An exact rational differential, with all denominators retained. -/
def ExactDerivative (r d : Polynomial K) : Prop :=
  ∃ f g : Polynomial K, g ≠ 0 ∧
    (Polynomial.derivative f*g-f*Polynomial.derivative g)*d = r*g^2

/-- Taking the residue of the second trace gives a rational primitive.
The leading coefficient in Y need not be constant. -/
theorem Fraction.exact_of_keller [CharZero K] (h : Fraction P Q m A R)
    (hp : Top (axis 1) P m) (hm : 0 < m) (ht : slice P m ≠ 0) (hj : Keller P Q) :
    ExactDerivative (slice R (m-1)) (A*slice P m) := by
  obtain ⟨J,hJ,hⱼ⟩ := hj
  have hc : -jac P (Q^2) = C (-(2*J))*Q := by
    rw [jac_pow_right,hⱼ,map_neg,map_mul]
    norm_num [map_ofNat]
    ring
  obtain ⟨_,hx⟩ := bound_exists (Q^2*pderiv 1 P) (axis 1)
  obtain ⟨_,hy⟩ := bound_exists (Q^2*pderiv 0 P) (axis 1)
  obtain ⟨i,S,hs⟩ := fraction hp.bound hm hx
  obtain ⟨j,T,hT⟩ := fraction hp.bound hm hy
  have he := h.trace_eq hp hm hc hs hT (pow_ne_zero j ht)
  let c := -(2*J)
  have hn : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hJ)
  refine ⟨Polynomial.C c⁻¹*slice S (m-1),slice P m^i*slice P m,
    mul_ne_zero (pow_ne_zero i ht) ht,?_⟩
  rw [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hn)
  have hv : Polynomial.C c*Polynomial.C c⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hn,map_one]
  change Polynomial.C c*_ * _ * _ = _ at he
  linear_combination -(slice P m)*he + (A*slice P m*
    (Polynomial.derivative (slice S (m-1))*(slice P m^i*slice P m) -
      slice S (m-1)*Polynomial.derivative (slice P m^i*slice P m)))*hv

end J2.Residue
