module

public import J2.Primitive.Column
public import J2.Local.Congruence
public import J2.Poles.Forced

/-!
# Compressing a crossing on a cyclic cover

For D = B, u ≡ 1 mod v and a full top vertex, the column coordinates
can be descended to ordinary degree while preserving the cyclic action.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Cover

variable {K : Type*} [Field K] {P Q H : Plane K} {f : Polynomial K} {z J a : K}
  {g r s M B u v c k l m n : ℕ}

theorem parity (hu : u ≡ 1 [MOD v]) (h : Bound (mixed u v) P m) :
    Congruent (reindex (mixed u v) m 1 P) v m := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_hit hd
  have ht := h e he
  rw [wt_mixed,← Nat.cast_mul,← Nat.cast_mul] at ht
  rw [idx_left,idx_right,wt_mixed,← Nat.cast_mul,← Nat.cast_mul]
  have hv : v*e 0 ≡ 0 [MOD v] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have h₁ : u*e 1 ≡ e 1 [MOD v] := by simpa using hu.mul_right (e 1)
  have h₂ := (Nat.ModEq.refl m).add hv
  rw [add_zero] at h₂
  exact ((Nat.ModEq.refl _).add h₁.symm).trans (by
    rw [show ((m:ℤ)-(↑(u*e 1:ℕ)-↑(v*e 0:ℕ))).toNat+u*e 1 = m+v*e 0 by omega]
    exact h₂)

theorem high (he : B+v*g = B*(u+v)) (hp : P.totalDegree = r*g)
    (h : Bound (mixed u v) P (↑(r*B:ℕ))) :
    Level (dir 1 (↑(u+v:ℕ))) (reindex (mixed u v) (↑(r*B:ℕ)) 1 P) (r*B) := by
  intro d hd
  obtain ⟨w,hw,rfl⟩ := reindex_hit hd
  have hh := degree_mem hw
  rw [degree_pair,hp] at hh
  have ht : v*w 0+v*w 1 ≤ v*(r*g) := by rw [← mul_add]; exact Nat.mul_le_mul_left _ hh
  have hs : r*B+v*(r*g) = r*B*(u+v) := by rw [mul_left_comm v r,← mul_add,he,mul_assoc]
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hw)),wt_mixed,dir_one,
    mul_one,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
    Nat.mul_add (w 1),mul_comm (w 1) u,mul_comm (w 1) v]
  omega

theorem diag (h : Bound ordinary P m) : Level (dir 1 1) P m := by
  rw [show dir 1 1 = ordinary by funext i; simp [dir,ordinary]]
  simpa [Level,ordinary] using h

theorem scaled (h : Congruent P v m) (z : K) : Congruent (C z*P) v m := by
  simpa using (congruent_C z v).mul h

structure Data (r s B c v : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  axis : AxisData (r*B) (s*B) c ((r+s)*B-c) P Q (f^r) (f^s) J
  monic : f.Monic
  degree : f.natDegree = B
  left : Congruent P v (r*B)
  right : Congruent Q v (s*B)
  first : Bound ordinary P (↑(r*B:ℕ))
  second : Bound ordinary Q (↑(s*B:ℕ))

theorem monic (h : Bound ordinary P m) (hf : f.Monic) (hd : f.natDegree = m)
    (he : border P = f) : MonicY P m := by
  have hh : Bound (dir 1 1) P ((m:ℤ)*1) := diag h
  refine ⟨hh.axis_of_level (by decide),?_⟩
  rw [hh.slice_corner,he,← hd,Polynomial.coeff_natDegree,hf.leadingCoeff,map_one]

theorem Data.first_monic (h : Data r s B c v P Q f J) : MonicY P (r*B) :=
  Cover.monic h.first (h.monic.pow r) (by rw [Polynomial.natDegree_pow,h.degree]) h.axis.first

theorem Data.second_monic (h : Data r s B c v P Q f J) : MonicY Q (s*B) :=
  Cover.monic h.second (h.monic.pow s) (by rw [Polynomial.natDegree_pow,h.degree]) h.axis.second

end J2.Cover
