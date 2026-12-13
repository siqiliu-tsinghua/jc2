module

public import J2.Local.Reindex

/-!
# The bracket after clearing the two external powers

With X = 1/t, the operator R - X∂X is t∂t on t^R P(1/t,Y)
after the factor t^R has been removed. The local bracket records
the Euler derivative in the first variable and ∂Y in the second.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {R S : ℤ}

def radial (R : ℤ) (P : Plane K) : Plane K :=
  (R : Plane K) * P - x K * pderiv 0 P

def localJac (R S : ℤ) (P Q : Plane K) : Plane K :=
  radial R P * pderiv 1 Q - pderiv 1 P * radial S Q

def weightedEuler (w : Weight) (P : Plane K) : Plane K :=
  (w 0 : Plane K) * (x K * pderiv 0 P) + (w 1 : Plane K) * (y K * pderiv 1 P)

theorem weightedEuler_monomial (w : Weight) (m : Exponent) (c : K) :
    weightedEuler w (monomial m c) = (wt w m : Plane K) * monomial m c :=
  euler (isWeightedHomogeneous_monomial w m c rfl)

theorem Bound.reindex_radial (hp : Bound w P R) (i : Fin 2) :
    radial R (reindex w R i P) = reindex w R i (weightedEuler w P) := by
  rw [P.as_sum]
  simp only [weightedEuler,radial,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [show _ + _ = _ from weightedEuler_monomial w m (P.coeff m),reindex_int_mul,
    reindex_monomial,x,X_mul_pderiv_monomial,idx_left,nsmul_eq_mul]
  have he : (((R - wt w m).toNat : ℕ) : Plane K) = (R:Plane K) - (wt w m:Plane K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (hp m hm)),Int.cast_sub]
  rw [he]
  ring

theorem Bound.euler (hp : Bound w P R) : Bound w (weightedEuler w P) R := by
  unfold weightedEuler
  rw [← map_intCast (C : K →+* Plane K),← map_intCast (C : K →+* Plane K)]
  exact ((((bound_x K w).mul (hp.partial 0)).mono (by omega : w 0 + (R - w 0) ≤ R)).C_mul _).add
    ((((bound_y K w).mul (hp.partial 1)).mono (by omega : w 1 + (R - w 1) ≤ R)).C_mul _)

theorem Bound.radial (hp : Bound w P R) (E : ℤ) : Bound w (J2.radial E P) R := by
  unfold J2.radial
  rw [← map_intCast (C : K →+* Plane K)]
  exact (hp.C_mul _).sub (((bound_x K w).mul (hp.partial 0)).mono (by omega))

theorem Bound.localJac (hp : Bound w P R) (hq : Bound w Q S) (E F : ℤ) :
    Bound w (J2.localJac E F P Q) (R+S-w 1) :=
  (((hp.radial E).mul (hq.partial 1)).mono (by omega)).sub
    (((hp.partial 1).mul (hq.radial F)).mono (by omega))

theorem Bound.face_radial (hp : Bound w P R) (E : ℤ) :
    face w R (J2.radial E P) = J2.radial E (face w R P) := by
  have he := (bound_x K w).face_mul (hp.partial 0)
  rw [show w 0 + (R-w 0) = R by omega,face_partial,
    show face w (w 0) (x K) = x K from
      (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same] at he
  rw [J2.radial,map_sub,he,← map_intCast (C : K →+* Plane K),face_C_mul,map_intCast]
  rfl

theorem Bound.face_localJac (hp : Bound w P R) (hq : Bound w Q S) (E F : ℤ) :
    face w (R+S-w 1) (J2.localJac E F P Q) =
      J2.localJac E F (face w R P) (face w S Q) := by
  have h₁ := (hp.radial E).face_mul (hq.partial 1)
  have h₂ := (hp.partial 1).face_mul (hq.radial F)
  rw [show R+(S-w 1) = R+S-w 1 by omega,hp.face_radial,face_partial] at h₁
  rw [show R-w 1+S = R+S-w 1 by omega,hq.face_radial,face_partial] at h₂
  rw [J2.localJac,map_sub,h₁,h₂]
  rfl

theorem radial_subst_y (R : ℤ) (P V : Plane K) :
    radial R (subst (x K) V P) =
      subst (x K) V (radial R P) - x K * subst (x K) V (pderiv 1 P) * pderiv 0 V := by
  rw [radial,pderiv_subst,radial,map_sub,map_mul,map_mul,subst_x,map_intCast]
  rw [x,pderiv_X_self]
  ring

theorem localJac_subst_y (R S : ℤ) (P Q V : Plane K) :
    localJac R S (subst (x K) V P) (subst (x K) V Q) =
      subst (x K) V (localJac R S P Q) * pderiv 1 V := by
  rw [localJac,radial_subst_y,radial_subst_y,pderiv_subst,pderiv_subst,
    localJac,map_sub,map_mul,map_mul,x,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
  ring

end J2
