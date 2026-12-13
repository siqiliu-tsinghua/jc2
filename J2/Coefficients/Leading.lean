module

public import J2.Coefficients.Shift
public import J2.Univariate.Euler

/-! # The equation of the highest row in a local bracket -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {m n : ℕ} {E F b : ℤ}

structure MonicY (P : Plane K) (m : ℕ) : Prop where
  bound : Bound (axis 1) P m
  top : slice P m = 1

theorem MonicY.pow (hp : MonicY P m) (n : ℕ) : MonicY (P^n) (n*m) :=
  ⟨by rw [Nat.cast_mul]; exact hp.bound.pow n,by rw [hp.bound.slice_pow,hp.top,one_pow]⟩

theorem MonicY.mul (hp : MonicY P m) (hq : MonicY Q n) : MonicY (P*Q) (m+n) :=
  ⟨by rw [Nat.cast_add]; exact hp.bound.mul hq.bound,by rw [hp.bound.slice_mul hq.bound,
    hp.top,hq.top,one_mul]⟩

theorem MonicY.sub (hp : MonicY P m) (hq : MonicY Q m) :
    Bound (axis 1) (P-Q) ((m:ℤ)-1) :=
  (hp.bound.sub hq.bound).drop_slice (by rw [slice_sub,hp.top,hq.top,sub_self])

theorem MonicY.add (hp : MonicY P m) (hq : Bound (axis 1) Q b) (hlt : b < m) :
    MonicY (P+Q) m :=
  ⟨hp.bound.add (hq.mono hlt.le),by rw [slice_add,hp.top,hq.slice_zero hlt,add_zero]⟩

theorem MonicY.euler (hp : MonicY P m) (hq : Bound (axis 1) Q n)
    (hj : Bound (axis 1) (localJac E F P Q) b) (hl : b < (m:ℤ)+n-1) :
    eulerOp (F*m-E*n) m (slice Q n) = 0 := by
  have he := hp.bound.face_localJac hq E F
  rw [show axis 1 1 = 1 from rfl,hj.face_zero hl] at he
  have he' := congrArg row he
  have ht := hp.top
  unfold slice stripe at ht
  rw [map_zero,localJac,map_sub,map_mul,map_mul,row_deriv_y (homogeneous_face _ _ _),
    row_deriv_y (homogeneous_face _ _ _),radial,radial] at he'
  simp only [map_sub,map_mul,map_intCast,row_deriv_x,row_x,ht,Polynomial.derivative_one] at he'
  unfold eulerOp slice stripe
  push_cast
  linear_combination he'

theorem MonicY.euler_at (hp : MonicY P m) (hq : Bound (axis 1) Q n)
    (E F : ℤ) (h : 1 ≤ m+n) :
    slice (localJac E F P Q) (m+n-1) = - eulerOp (F*m-E*n) m (slice Q n) := by
  have he := congrArg row (hp.bound.face_localJac hq E F)
  rw [show axis 1 1 = 1 from rfl] at he
  have ht := hp.top
  unfold slice stripe at ht
  unfold slice stripe eulerOp
  rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one,he,localJac,map_sub,map_mul,map_mul,
    row_deriv_y (homogeneous_face _ _ _),row_deriv_y (homogeneous_face _ _ _),
    radial,radial]
  simp only [map_sub,map_mul,map_intCast,row_deriv_x,row_x,ht,Polynomial.derivative_one]
  push_cast; ring

end J2
