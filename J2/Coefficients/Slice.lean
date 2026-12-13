module

public import J2.Coefficients.Plane
public import J2.Local.Column

/-! # Coefficients in Y, viewed as polynomials in X -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {i j m n : ℕ} {a b : ℤ}

def slice (P : Plane K) (j : ℕ) : Polynomial K := row (stripe P j)

theorem slice_coeff (P : Plane K) (i j : ℕ) : (slice P j).coeff i = entry P i j := by
  rw [slice,row_coeff (homogeneous_face _ _ _)]
  exact entry_face (by simp)

theorem slice_border (P : Plane K) (j : ℕ) : (slice P j).eval 0 = (border P).coeff j := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,slice_coeff,border_coeff,entry]

theorem slice_ext (h : ∀ j, slice P j = slice Q j) : P = Q := by
  ext d
  have he := congrArg (fun f => Polynomial.coeff f (d 0)) (h (d 1))
  simpa only [slice_coeff,entry,idx_eta] using he

theorem slice_add (P Q : Plane K) (j : ℕ) :
    slice (P+Q) j = slice P j+slice Q j := by simp [slice,stripe]

theorem slice_sub (P Q : Plane K) (j : ℕ) :
    slice (P-Q) j = slice P j-slice Q j := by simp [slice,stripe]

@[simp] theorem slice_zero (j : ℕ) : slice (0 : Plane K) j = 0 := by simp [slice,stripe]

theorem slice_scale (r : K) (P : Plane K) (j : ℕ) :
    slice (C r*P) j = Polynomial.C r*slice P j := by
  ext i
  rw [Polynomial.coeff_C_mul,slice_coeff,slice_coeff,entry_scale]

theorem slice_int (a : ℤ) (P : Plane K) (j : ℕ) :
    slice ((a:Plane K)*P) j = a*slice P j := by
  rw [← map_intCast (C : K →+* Plane K),slice_scale,map_intCast]

theorem slice_nat (a : ℕ) (P : Plane K) (j : ℕ) :
    slice ((a:Plane K)*P) j = a*slice P j := by
  rw [← map_natCast (C : K →+* Plane K),slice_scale,map_natCast]

theorem slice_mul (P Q : Plane K) (j : ℕ) :
    slice (P*Q) j = ∑ l ∈ Finset.range (j+1), slice P l * slice Q (j-l) := by
  ext i
  rw [slice_coeff,entry_mul,Finset.sum_comm,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun u v => (slice P l).coeff u*(slice Q (j-l)).coeff v)]
  simp only [slice_coeff]

theorem slice_xy (m n j : ℕ) :
    slice (x K^m*y K^n) j = if n = j then Polynomial.X^m else 0 := by
  ext i
  rw [slice_coeff,entry_xy]
  by_cases h : n = j
  · simp [h,Polynomial.coeff_X_pow,eq_comm]
  · simp [h]

theorem slice_y_pow (n j : ℕ) :
    slice (y K^n) j = if n = j then 1 else 0 := by
  simpa using slice_xy (K := K) 0 n j

theorem slice_x_pow (n j : ℕ) :
    slice (x K^n) j = if 0 = j then Polynomial.X^n else 0 := by
  simpa using slice_xy (K := K) n 0 j

theorem slice_dx (P : Plane K) (j : ℕ) :
    slice (pderiv 0 P) j = Polynomial.derivative (slice P j) := by
  ext i
  rw [slice_coeff,entry_dx,Polynomial.coeff_derivative,slice_coeff]

theorem slice_dy (P : Plane K) (j : ℕ) :
    slice (pderiv 1 P) j = (j+1:Polynomial K)*slice P (j+1) := by
  ext i
  rw [slice_coeff,entry_dy,← map_one (Polynomial.C : K →+* Polynomial K),
    ← map_natCast (Polynomial.C : K →+* Polynomial K),← map_add,Polynomial.coeff_C_mul,
    slice_coeff,mul_comm]

theorem slice_x_mul (P : Plane K) (j : ℕ) :
    slice (x K*P) j = Polynomial.X*slice P j := by
  rw [slice_mul,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos j))]
  · simp [show slice (x K) 0 = Polynomial.X from by simpa using slice_x_pow (K := K) 1 0]
  · intro b _ hb
    have ht : slice (x K) b = 0 := by simpa [Ne.symm hb] using slice_x_pow (K := K) 1 b
    rw [ht,zero_mul]

theorem slice_radial (E : ℤ) (P : Plane K) (j : ℕ) :
    slice (radial E P) j = (E:Polynomial K)*slice P j-Polynomial.X*Polynomial.derivative (slice P j) := by
  rw [radial,slice_sub,slice_int,slice_x_mul,slice_dx]

theorem slice_bracket (E F : ℤ) (P Q : Plane K) (j : ℕ) :
    slice (localJac E F P Q) j =
      ∑ l ∈ Finset.range (j+1),
        (((E:Polynomial K)*slice P l-Polynomial.X*Polynomial.derivative (slice P l)) *
          ((↑(j-l:ℕ)+1:Polynomial K)*slice Q (j-l+1)) -
        ((l+1:Polynomial K)*slice P (l+1)) *
          ((F:Polynomial K)*slice Q (j-l)-Polynomial.X*Polynomial.derivative (slice Q (j-l)))) := by
  simp only [localJac,slice_sub,slice_mul,slice_radial,slice_dy,Finset.sum_sub_distrib]

theorem Bound.slice_zero (hp : Bound (axis 1) P a) (h : a < j) : slice P j = 0 := by
  rw [slice,stripe,hp.face_zero h,map_zero]

theorem Bound.slice_mul (hp : Bound (axis 1) P m) (hq : Bound (axis 1) Q n) :
    slice (P*Q) (m+n) = slice P m * slice Q n := by
  rw [slice,stripe,Nat.cast_add,hp.face_mul hq,map_mul]
  rfl

theorem horizontal_bound (h : ∀ j : ℕ, a < j → slice P j = 0) : Bound (axis 1) P a := by
  intro d hd
  rw [wt_axis]
  by_contra! hh
  apply mem_support_iff.mp hd
  rw [← idx_eta d]
  change entry P (d 0) (d 1) = 0
  rw [← slice_coeff,h _ hh]
  exact Polynomial.coeff_zero _

theorem Bound.axis_of_level (hp : Bound (dir 1 a) P (m*a)) (ha : 0 < a) :
    Bound (axis 1) P m := by
  intro d hd
  have ht := hp d hd
  rw [wt_dir] at ht
  rw [wt_axis]
  exact le_of_mul_le_mul_right (by omega) ha

theorem Bound.slice_degree (hp : Bound (dir 1 a) P b) (hle : b ≤ n+j*a) :
    (slice P j).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  rw [slice_coeff]
  by_contra hn
  have ht := hp _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at ht
  omega

theorem Bound.slice_corner (hp : Bound (dir 1 a) P (m*a)) :
    slice P m = Polynomial.C ((border P).coeff m) := by
  have ht := hp.slice_degree (j := m) (n := 0) (by omega)
  rw [← slice_border,← Polynomial.coeff_zero_eq_eval_zero]
  exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ht)

/-- Embed the first coefficient ring back into the plane. -/
def along : Polynomial K →ₐ[K] Plane K := Polynomial.aeval (x K)

@[simp] theorem along_C (c : K) : along (Polynomial.C c) = C c := Polynomial.aeval_C _ _

@[simp] theorem along_X : along Polynomial.X = x K := Polynomial.aeval_X _

theorem slice_along (p : Polynomial K) (j : ℕ) : slice (along p) j = if 0 = j then p else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,slice_add,hp,hq]; split <;> simp
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,along_C,along_X,slice_scale,
      slice_x_pow]
    split <;> simp

theorem slice_along_mul (p : Polynomial K) (P : Plane K) (j : ℕ) :
    slice (along p*P) j = p*slice P j := by
  rw [slice_mul,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos j))]
  · simp [slice_along]
  · intro b _ hb
    simp [slice_along,Ne.symm hb]

theorem slice_along_term (p : Polynomial K) (m j : ℕ) :
    slice (along p*y K^m) j = if m = j then p else 0 := by
  rw [slice_along_mul,slice_y_pow]
  split <;> simp

theorem along_bound (p : Polynomial K) : Bound (axis 1) (along p) 0 := by
  apply horizontal_bound
  intro j hj
  rw [slice_along,ite_eq_right (by omega)]

theorem along_degree {p : Polynomial K} (h : p.natDegree ≤ n) (a : ℤ) :
    Bound (dir 1 a) (along p) n := by
  intro d hd
  have ht := along_bound p d hd
  rw [wt_axis] at ht
  have hd' : d 1 = 0 := by omega
  have hn : p.coeff (d 0) ≠ 0 := by
    have hs := slice_coeff (along p) (d 0) (d 1)
    rw [slice_along,ite_eq_left hd'.symm,entry,idx_eta] at hs
    rw [hs]
    exact mem_support_iff.mp hd
  rw [wt_dir,hd',Nat.cast_zero,zero_mul,add_zero,mul_one]
  exact_mod_cast (Polynomial.le_natDegree_of_ne_zero hn).trans h

theorem border_along (p : Polynomial K) : border (along p) = Polynomial.C (p.eval 0) := by
  ext j
  rw [← slice_border,slice_along,Polynomial.coeff_C]
  by_cases hj : j = 0 <;> simp [hj,Ne.symm]

theorem along_dy (p : Polynomial K) : pderiv 1 (along p) = 0 := by
  apply slice_ext
  intro j
  simp [slice_dy,slice_along]

end J2
