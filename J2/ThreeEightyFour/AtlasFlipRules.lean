module

public import J2.ThreeEightyFour.AtlasRim
import J2.Local.Unpad
import J2.Residue.PowerEquality

/-! # Arithmetic for reversing total degree -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

theorem flip_add (A : ℤ) (P Q : Plane K) : flip A (P+Q) = flip A P+flip A Q :=
  map_add _ _ _

theorem flip_sub (A : ℤ) (P Q : Plane K) : flip A (P-Q) = flip A P-flip A Q :=
  map_sub _ _ _

theorem flip_scale (A : ℤ) (c : K) (P : Plane K) : flip A (C c*P) = C c*flip A P :=
  reindex_C_mul _ _ _ _ _

theorem flip_double (A : ℤ) (P : Plane K) : flip A (2*P) = 2*flip A P := by
  rw [two_mul,flip_add,two_mul]

theorem flip_triple (A : ℤ) (P : Plane K) : flip A (3*P) = 3*flip A P := by
  rw [← map_ofNat (C : K →+* Plane K) 3,flip_scale]

theorem flip_product (hp : Bound (dir 1 1) P A) (hq : Bound (dir 1 1) Q B) (he : u = A+B) :
    flip u (P*Q) = flip A P*flip B Q := by
  subst u
  exact hp.reindex_mul hq 1

theorem flip_pow (hp : Bound (dir 1 1) P A) (n : ℕ) (he : u = n*A) :
    flip u (P^n) = flip A P^n := by
  subst u
  exact hp.reindex_pow 1 n

theorem flip_xy (i j : ℕ) (c : K) :
    flip A (C c*(x K^i*y K^j)) = C c*(x K^(A-(i+j)).toNat*y K^j) := by
  rw [flip,reindex_xy]
  simp

theorem flip_x (K : Type*) [Field K] : flip 1 (x K) = 1 := by
  simpa using flip_xy (A := 1) 1 0 (1:K)

theorem flip_y (K : Type*) [Field K] : flip 1 (y K) = y K := by
  simpa using flip_xy (A := 1) 0 1 (1:K)

theorem flip_shift (hp : Bound (dir 1 1) P A) (m : ℕ) (he : u = m+A) :
    flip u (x K^m*P) = flip A P := by
  rw [flip_product ((tx K).bound.pow m) hp (by omega),flip_pow (tx K).bound m rfl,
    flip_x,one_pow,one_mul]

end J2.ThreeEightyFour.Atlas
