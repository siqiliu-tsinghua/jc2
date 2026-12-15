module

public import J2.Approx.Window
public import J2.Approx.Reverse

/-! # The balanced multiplier is unchanged by a split of slope one half -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Cluster Residue

variable {K : Type*} [Field K] {P Q : Plane K} {a b n m : ℕ}

theorem Bound.inward_mul (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n))) :
    Bound (inward a b) (P*Q) (-((a:ℤ)*↑(m+n:ℕ))) := by
  rw [Nat.cast_add,mul_add,neg_add]
  exact hp.mul hq

theorem Bound.focus_mul (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n))) :
    focus a b (m+n) (P*Q) = focus a b m P * focus a b n Q := by
  rw [focus,Nat.cast_add,mul_add,neg_add,hp.reindex_mul hq]
  rfl

namespace Approx
variable (k : ℕ) (d : K)

theorem balanced_level : Level (dir 1 1) (balanced k d) (2*k+1) := by
  apply ((((bound_y _ _).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul d).mono (by decide : dir 1 1 0 ≤ dir 1 1 1)))).pow k).mul
    (bound_y _ _)).mono
  simp only [dir_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  omega

theorem balanced_bound :
    Bound (inward ↑(1:ℕ) ↑(2:ℕ)) (balanced k d) (-((↑(1:ℕ):ℤ)*↑(2*k+1:ℕ))) := by
  apply ((((bound_y _ _).mul ((bound_y _ _).sub
    (((bound_x _ _).C_mul d).mono (by decide : inward 1 2 0 ≤ inward 1 2 1)))).pow k).mul
    (bound_y _ _)).mono
  simp only [inward_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  omega

theorem balanced_focus : focus 1 2 (2*k+1) (balanced k d) = balanced k d := by
  have hb := balanced_bound k d
  have hh := zoom_eq (a := 1) (b := 2) (m := 2*k+1) (by simpa using hb)
  have he : zoom 1 2 (balanced k d) = x K^(2*k+1)*balanced k d := by
    rw [balanced,zoom,map_mul,map_pow,map_mul,map_sub,map_mul,subst_y,subst_x,subst_C,
      pow_one,show x K*y K-MvPolynomial.C d*x K^2 = x K*(y K-MvPolynomial.C d*x K) by ring,
      show x K*y K*(x K*(y K-MvPolynomial.C d*x K)) =
        x K^2*(y K*(y K-MvPolynomial.C d*x K)) by ring,mul_pow,← pow_mul,pow_succ]
    ring
  rw [he] at hh
  unfold focus
  simpa using (mul_left_cancel₀ (pow_ne_zero (2*k+1) (MvPolynomial.X_ne_zero (R := K) (0:Fin 2))) hh).symm

theorem balanced_axis (T : Plane K) (j : ℕ) : entry (balanced k d*T) j 0 = 0 := by
  have hy : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
  rw [balanced,mul_right_comm,← slice_coeff,slice_mul]
  simp [hy]

end Approx

end J2
