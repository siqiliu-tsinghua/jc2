module

public import J2.TwoForty.Triple.Data

/-! # Projection to the odd rows of both moment relations -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {E F L R S : Plane K} {t J a b : K} {i : ℕ}

theorem Flat.proj1 (h : Flat L) (F E R : Plane K) :
    coeffX (L*F-E*R) 1 = border L*coeffX F 1-coeffX E 1*border R-border E*coeffX R 1 := by
  norm_num [coeffX_sub,coeffX_mul,Finset.sum_range_succ,h.one]
  ring

theorem Flat.proj2 (h : Flat L) (F : Plane K) (he : coeffX E 1 = 0) (R : Plane K) :
    coeffX (L*F-E*R) 2 = border L*coeffX F 2-coeffX E 2*border R-border E*coeffX R 2 := by
  norm_num [coeffX_sub,coeffX_mul,Finset.sum_range_succ,h.one,h.two,he]
  ring

theorem Flat.proj3 (h : Flat L) (F : Plane K) (he : coeffX E 1 = 0) (hr : coeffX R 1 = 0) :
    coeffX (L*F-E*R) 3 = border L*coeffX F 3-coeffX E 3*border R-border E*coeffX R 3 := by
  norm_num [coeffX_sub,coeffX_mul,Finset.sum_range_succ,h.one,h.two,h.three,he,hr]
  ring

theorem Flat.proj5 (h : Flat L) (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0)
    (hr : coeffX R 1 = 0) (hr' : coeffX R 3 = 0) :
    coeffX (L*F-E*R) 5 =
      border L*coeffX F 5-coeffX E 5*border R-border E*coeffX R 5-coeffX E 3*coeffX R 2 := by
  norm_num [coeffX_sub,coeffX_mul,Finset.sum_range_succ,h.one,h.two,h.three,h.five,he,hf,hr,hr']
  ring

theorem square1 (he : coeffX E 1 = 0) : coeffX (E^2) 1 = 0 := by
  norm_num [pow_two,coeffX_mul,Finset.sum_range_succ,he]

theorem square3 (he : coeffX E 1 = 0) :
    coeffX (E^2) 3 = border E*coeffX E 3+border E*coeffX E 3 := by
  norm_num [pow_two,coeffX_mul,Finset.sum_range_succ,he]
  ring

theorem square5 (he : coeffX E 1 = 0) :
    coeffX (E^2) 5 = border E*coeffX E 5+border E*coeffX E 5+
      (coeffX E 2*coeffX E 3+coeffX E 2*coeffX E 3) := by
  norm_num [pow_two,coeffX_mul,Finset.sum_range_succ,he]
  ring

variable {T U V A : Polynomial K} {m n l : ℕ}

theorem deg_sum (ht : T.natDegree ≤ m) (hu : U.natDegree ≤ m) :
    (T+U).natDegree ≤ m := (natDegree_add_le ..).trans (max_le ht hu)

theorem deg_diff (ht : T.natDegree ≤ m) (hu : U.natDegree ≤ m) :
    (T-U).natDegree ≤ m := (natDegree_sub_le ..).trans (max_le ht hu)

theorem deg_prod (ht : T.natDegree ≤ m) (hu : U.natDegree ≤ n) :
    (T*U).natDegree ≤ m+n := (natDegree_mul_le ..).trans (Nat.add_le_add ht hu)

theorem degree_restore (ht : (T-U).natDegree ≤ m) (hu : U.natDegree ≤ m) :
    T.natDegree ≤ m := by simpa using deg_sum ht hu

theorem degree_zero (ht : (T-A*U).natDegree ≤ m) (hu : T.natDegree ≤ m)
    (ha : m < A.natDegree) : U = 0 :=
  part_unique (T := 0) ht (by simpa using hu) ha

theorem square2_degree (h : (border E).natDegree ≤ m)
    (ht : (coeffX E 2).natDegree ≤ m) (he : coeffX E 1 = 0) :
    (coeffX (E^2) 2).natDegree ≤ m+m := by
  norm_num [pow_two,coeffX_mul,Finset.sum_range_succ,he]
  exact deg_sum (deg_prod h ht) (deg_prod ht h)

end J2.TwoForty.First
