module

public import J2.Moment.Tilt
public import J2.Poles.Covered

/-! # Descending the boundary coefficients through a ramified child -/

@[expose] public section
noncomputable section
namespace J2.CoverTilt
open Polynomial Residue Moment Poles Cluster

variable {K : Type*} [Field K] {P Q U V : Plane K}
  {m n k l v i j : ℕ} {a b z : K} {f g : Polynomial K}

/-- The right edge of the lowered child still records the border of
the old column. The common constant depends on its normalization. -/
structure Row (v i k : ℕ) (U : Plane K) (f : Polynomial K) : Prop where
  cap : Trapezoid U v i k
  edge : ∃ a : K, ∀ j, entry U j (k+v*j) = a*f.coeff (k+v*j)

theorem right (hv : 0 < v) (hp : Bound (dir (-1) 1) (ramify v U) k) :
    Bound (dir (-(v:ℤ)) 1) U k := by
  intro d hd
  have ht : idx (v*d 0) (d 1) ∈ (ramify v U).support := by
    apply MvPolynomial.mem_support_iff.mpr
    have hh := entry_zoom 0 hv U (d 0) (d 1)
    rw [zero_mul,add_zero,entry,entry,idx_eta] at hh
    rw [ramify,hh]
    exact MvPolynomial.mem_support_iff.mp hd
  have hh := hp _ ht
  rw [wt_dir,idx_left,idx_right,Nat.cast_mul] at hh
  rw [wt_dir,mul_neg,mul_comm (↑(d 0):ℤ)]
  omega

theorem edge (hv : 0 < v) (hp : Bound (inward 1 1) P (-(k:ℤ)))
    (he : child k a 0 P = ramify v U) (j : ℕ) :
    entry U j (k+v*j) = a*(border P).coeff (k+v*j) := by
  have hh := entry_zoom 0 hv U j (k+v*j)
  rw [zero_mul,add_zero,← ramify,← he,child,entry_scale,center,map_zero,add_zero,subst_id] at hh
  have hq : zoom 1 1 P = x K^k*focus 1 1 k P := by
    simpa only [focus,Nat.cast_one,one_mul] using
      (zoom_eq (a := 1) (b := 1) (m := k) (P := P) (by simpa using hp))
  have ht := entry_zoom 1 (by decide : 0 < 1) P 0 (k+v*j)
  rw [hq,mul_zero,zero_add,one_mul,← slice_coeff,slice_x_pow_mul,
    Nat.add_comm k (v*j),coeff_X_pow_mul,slice_coeff] at ht
  rw [← hh,border_coeff,Nat.add_comm k (v*j)]
  exact congrArg (a * ·) ht

theorem row (hv : 0 < v) (hp : Bound (inward 1 1) P (-(k:ℤ)))
    (he : child k a 0 P = ramify v U) (hb : Bound ordinary P m)
    (hi : k+v*i=m) (z : K) : Row v i k (center z U) (border P) := by
  have he' : child k a z P = ramify v (center z U) := by
    calc
      _ = center z (child k a 0 P) := by simp [child,center,subst_id]
      _ = _ := by rw [he]; simp [center,ramify,zoom,subst_subst]
  refine ⟨⟨ramify_cap hv (he' ▸ child_left hp (Cover.diag hb) hi),
    right hv (he' ▸ child_right hp)⟩,a,?_⟩
  have he'' := child_shift (a := a) (z := 0) hp 0 z
  rw [he] at he''
  have hcen : subst (x K) (shiftY 0 z) (ramify v U) = ramify v (center z U) := by
    simp [shiftY,ramify,center,zoom,subst_subst]
  rw [hcen] at he''
  have hg := edge hv (step_inward hp 0 z) he''
  rw [border_subst,show border (shiftY (0+1) z) = X by simp [shiftY],comp_X] at hg
  exact hg

end J2.CoverTilt
