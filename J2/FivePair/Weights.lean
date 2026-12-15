module

public import J2.FivePair.Half

/-! # Cubic and quartic multipliers at a half-slope pair -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

/-- At the double center, resolve the two possible nonzero centers on
the half slope. The last factor also follows the separate simple center. -/
def paired (i : ℕ) (a b c : K) : Plane K :=
  y K^i * (y K^2-C a*x K)*(y K-C b*x K-C c)

def back (i : ℕ) (a b c : K) : Plane K :=
  y K^i * (y K^2-C a*x K)*(y K-C b-C c*x K)

theorem paired_level (i : ℕ) (a b c : K) : Level (dir 1 1) (paired i a b c) (i+3) := by
  have hy := bound_y K (dir 1 1)
  have hx := bound_x K (dir 1 1)
  unfold Level
  rw [Nat.cast_add,dir_one,mul_one]
  refine (((hy.pow i).mul ((hy.pow 2).sub ((hx.C_mul a).mono (by decide)))).mul
    ((hy.sub (hx.C_mul b)).sub ((bound_C _ _).mono (by decide)))).mono ?_
  rw [dir_one]
  omega

theorem paired_invert (i : ℕ) (a b c : K) : invert 1 (i+3) (paired i a b c) = back i a b c := by
  have hy := bound_y K (dir 1 1)
  have hx := bound_x K (dir 1 1)
  have hc : Bound (dir 1 1) (C c) 1 := (bound_C _ _).mono (by decide)
  have hl := (hy.sub (hx.C_mul b)).sub hc
  have hg := (hy.pow 2).sub ((hx.C_mul a).mono (by decide))
  have he : reindex (dir 1 1) 1 1 (y K) = y K := by simpa using reindex_ypow K (dir 1 1) 1
  have hu : reindex (dir 1 1) 1 1 (x K) = 1 := reindex_x K (dir 1 1)
  have hw : reindex (dir 1 1) 2 1 (x K) = x K := by
    simpa using reindex_xy (dir 1 1) 2 1 0 (1:K)
  unfold invert paired back
  rw [Nat.cast_one,Nat.cast_add,mul_one,
    show (i:ℤ)+↑(3:ℕ) = i*dir 1 1 1 + (↑(2:ℕ)*dir 1 1 1) + dir 1 1 1 by
      rw [dir_one]; omega,
    ((hy.pow i).mul hg).reindex_mul hl,(hy.pow i).reindex_mul hg,reindex_ypow,
    map_sub,reindex_ypow,reindex_C_mul,map_sub,map_sub,reindex_C_mul,reindex_C]
  norm_num [he,hu,hw]

theorem at_half (i : ℕ) (a b c : K) :
    zoom 1 2 (center 0 (back i a b c)) =
      x K^(i+2) * (y K^i*(y K^2-C a)*(x K*y K-C b-C c*x K^2)) := by
  simp only [zoom,center,back,map_mul,map_sub,map_pow,map_zero,subst_y,subst_x,subst_C,
    pow_one,add_zero,mul_pow,pow_add]
  ring

theorem at_small (i : ℕ) (a b c : K) :
    zoom 1 1 (center b (back i a b c)) =
      x K^1*((x K*y K+C b)^i*((x K*y K+C b)^2-C a*x K)*(y K-C c)) := by
  simp only [zoom,center,back,map_mul,map_sub,map_pow,map_add,subst_y,subst_x,subst_C,pow_one,
    add_sub_cancel_right]
  ring

end J2.FivePair
