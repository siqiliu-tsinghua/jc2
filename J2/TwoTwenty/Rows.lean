module

public import J2.TwoTwenty.Physical

/-! # The two polynomial corrections to the pure corner -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {r s : ℕ} {δ J : K}
  {f g F G H I : Polynomial K}

/-- A pair of rows contributing to the reversed source. -/
def pair (r s i j : ℕ) (u v : Polynomial K) :=
  ((r:Polynomial K)-i)*u*(5*(s:Polynomial K)*v-GD.radial v) -
  ((s:Polynomial K)-j)*(5*(r:Polynomial K)*u-GD.radial u)*v

def linear (r s k : ℕ) (f g F G : Polynomial K) :=
  pair r s k 0 F g + pair r s 0 k f G

structure Rows (r s : ℕ) (δ J : K) (f g F G H I : Polynomial K) : Prop where
  pure : Pure r s f g J
  first : linear r s 1 f g F G = 3*(C δ*X)*(C J*X^31)
  second : linear r s 2 f g H I + pair r s 1 1 F G = 3*(C δ*X)^2*(C J*X^31)

open MvPolynomial in
theorem source_rows (J δ : K) :
    slice (x K^31*weight J δ) 5 = -3*(Polynomial.C δ*Polynomial.X)*(Polynomial.C J*Polynomial.X^31)
    ∧ slice (x K^31*weight J δ) 4 =
      -3*(Polynomial.C δ*Polynomial.X)^2*(Polynomial.C J*Polynomial.X^31) := by
  have hx : x K^31*weight J δ =
      MvPolynomial.C (-J)*(x K^31*y K^6) + MvPolynomial.C (-3*J*δ)*(x K^32*y K^5) +
      MvPolynomial.C (-3*J*δ^2)*(x K^33*y K^4) + MvPolynomial.C (-J*δ^3)*(x K^34*y K^3) := by
    simp [weight,map_ofNat]
    ring
  rw [hx]
  simp only [slice_add,slice_scale,slice_xy]
  constructor <;> norm_num [map_ofNat] <;> ring

theorem read_rows (hp : Bound (axis 1) P r) (hq : Bound (axis 1) Q s)
    (hrs : r+s = 7) (hr : r = 2 ∨ r = 3)
    (he : localJac (↑(r*5:ℕ)) (↑(s*5:ℕ)) P Q = x K^31*weight J δ) :
    linear r s 1 (slice P r) (slice Q s) (slice P (r-1)) (slice Q (s-1)) =
      3*(C δ*X)*(C J*X^31) ∧
    linear r s 2 (slice P r) (slice Q s) (slice P (r-2)) (slice Q (s-2)) +
      pair r s 1 1 (slice P (r-1)) (slice Q (s-1)) = 3*(C δ*X)^2*(C J*X^31) := by
  obtain ⟨ha,hb⟩ := source_rows J δ
  rw [← he,slice_bracket] at ha hb
  have hu (i : ℕ) (hi : r < i) := hp.slice_zero (j := i) (by omega)
  have hv (i : ℕ) (hi : s < i) := hq.slice_zero (j := i) (by omega)
  have hh : r = 2 ∧ s = 5 ∨ r = 3 ∧ s = 4 := by omega
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [Finset.sum_range_succ,hu,hv,linear,pair,GD.radial] at ha hb ⊢ <;>
    constructor
  all_goals first | linear_combination -ha | linear_combination -hb

theorem Form.rows (h : Form r s P Q δ J) (hrs : r+s = 7) (hr : r = 2 ∨ r = 3) :
    Rows r s δ J (head r P) (head s Q)
      (layer r P 1) (layer s Q 1) (layer r P 2) (layer s Q 2) := by
  have hh := read_rows (outer_bounds r P).right (outer_bounds s Q).right hrs hr (h.outer_source hrs)
  have hp (i : ℕ) (hi : i ≤ r) : slice (outer r P) (r-i) = layer r P i :=
    h.left.outer_row hi
  have hq (i : ℕ) (hi : i ≤ s) : slice (outer s Q) (s-i) = layer s Q i :=
    h.right.outer_row hi
  have hp' : slice (outer r P) r = head r P := by simpa using hp 0 (by omega)
  have hq' : slice (outer s Q) s = head s Q := by simpa using hq 0 (by omega)
  rw [hp 1 (by omega),hp 2 (by omega),hq 1 (by omega),hq 2 (by omega),hp',hq'] at hh
  exact ⟨h.pure hrs,hh.1,hh.2⟩

end J2.TwoTwenty
