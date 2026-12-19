module

public import J2.ThreeEightyFour.AtlasPieces

/-! # Weighted rows which may vanish -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {ω : Weight}

def band (ω : Weight) (A : ℤ) : Plane K →ₗ[K] K[X] := col.toLinearMap.comp (face ω A)

theorem band_prod (hp : Bound ω P A) (hq : Bound ω Q B) (he : u = A+B) :
    band ω u (P*Q) = band ω A P * band ω B Q := by
  subst u
  change col (face _ _ _) = col _ * col _
  rw [hp.face_mul hq,map_mul]

theorem band_power (hp : Bound ω P A) (n : ℕ) (he : u = n*A) :
    band ω u (P^n) = band ω A P ^ n := by
  subst u
  change col (face _ _ _) = col _ ^ n
  rw [hp.face_pow,map_pow]

theorem band_C (ω : Weight) (A : ℤ) (P : Plane K) (c : K) :
    band ω A (C c * P) = Polynomial.C c * band ω A P := by
  change col (face _ _ _) = _ * col _
  rw [face_C_mul,map_mul,col_C]

theorem band_num (ω : Weight) (A : ℤ) (P : Plane K) (n : ℕ) :
    band ω A ((n:Plane K) * P) = (n:K[X]) * band ω A P := by
  simpa using band_C ω A P (n:K)

theorem band_lower (hp : Bound ω P A) (he : A < u) : band ω u P = 0 := by
  change col (face _ _ _) = _
  rw [hp.face_zero he,map_zero]

theorem band_drop (hp : Bound ω P A) (hw : ω 0 ≠ 0) (h : band ω A P = 0) :
    Bound ω P (A-1) := by
  apply hp.drop
  by_contra hn
  exact profile_ne (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) hw hn h

theorem band_x (ω : Weight) (n : ℕ) (he : u = n*ω 0) :
    band ω u (x K^n) = 1 := by
  rw [band_power (bound_x K ω) n he]
  change col (face _ _ _) ^ n = _
  rw [(isWeightedHomogeneous_X K ω 0).weightedHomogeneousComponent_same,col_x,one_pow]

theorem band_shift (hp : Bound ω P A) (n : ℕ) (he : u = n*ω 0 + A) :
    band ω u (x K^n*P) = band ω A P := by
  rw [band_prod ((bound_x K ω).pow n) hp he,band_x _ _ rfl,one_mul]

theorem band_coeff (P : Plane K) (hw : ω 0 ≠ 0) (he : wt ω (idx i j) = A) :
    (band ω A P).coeff j = P.coeff (idx i j) := by
  have hh := profile_coeff (homogeneous_face ω A P) (by decide : (1:Fin 2) ≠ 0) hw he
  rw [idx_right,coeff_face,ite_eq_left_iff.mpr (by simp [he])] at hh
  exact hh

theorem band_border (P : Plane K) (m : ℕ) :
    (band hor (-(m:ℤ)) P).coeff m = (border P).coeff m := by
  rw [border_coeff,band_coeff (i := 0) _ (by decide) (by simp [wt_inward,hor])]

theorem band_le (P : Plane K) (he : ∀ m ∈ P.support, wt ω m = A → m 1 ≤ n) :
    (band ω A P).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_contra hn
  obtain ⟨m,hm,hk⟩ := profile_hit (P := face ω A P) (i := 1) hn
  obtain ⟨hm,hw⟩ := mem_face_iff.mp hm
  exact hi.not_ge (hk ▸ he m hm hw)

end J2.ThreeEightyFour.Atlas
