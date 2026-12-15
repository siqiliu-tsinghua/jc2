module

public import J2.LogBlock.Lift

/-! # The logarithmic numerator of a monic pair with a fixed point -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] {P Q U V A B : R[X]} {a b c : R} {i j e n : ℕ}

/-- Numerator of the logarithmic derivative with an optional fixed pole at zero. -/
def density (e : ℕ) (P Q : R[X]) :=
  X^e*(5*derivative P*Q-4*P*derivative Q)+(e:R[X])*P*Q

def product (e : ℕ) (P Q : R[X]) := X^e*(P*Q)

theorem density_mul (e : ℕ) (P Q A B : R[X]) :
    density e (P*A) (Q*B) = density e P Q*(A*B)+product e P Q*density 0 A B := by
  simp only [density,product,derivative_mul,pow_zero,Nat.cast_zero]
  ring

theorem monic_product (e : ℕ) (hp : P.Monic) (hq : Q.Monic) : (product e P Q).Monic :=
  (monic_X_pow _).mul (hp.mul hq)

theorem size (e : ℕ) (hp : P.Monic) (hq : Q.Monic) [Nontrivial R] :
    (product e P Q).natDegree = e+(P.natDegree+Q.natDegree) := by
  rw [product,(monic_X_pow _).natDegree_mul (hp.mul hq),natDegree_X_pow,hp.natDegree_mul hq]

def top (e : ℕ) (P Q : R[X]) :=
  C 5*((X*derivative P)*Q)-C 4*(P*(X*derivative Q))+C (e:R)*(P*Q)

theorem density_X (he : e ≤ 1) (P Q : R[X]) :
    X*density e P Q = X^e*top e P Q := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl|rfl <;>
    simp only [top,density,map_zero,map_one,map_ofNat,Nat.cast_zero,Nat.cast_one,pow_zero,pow_one] <;> ring

theorem radial_coeff (P : R[X]) (i : ℕ) : (X*derivative P).coeff i = i*P.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem radial_le (P : R[X]) : (X*derivative P).natDegree ≤ P.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [radial_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

theorem top_le (e : ℕ) (P Q : R[X]) : (top e P Q).natDegree ≤ P.natDegree+Q.natDegree := by
  unfold top
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add_right (radial_le _) _))
    exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add_left (radial_le _) _))
  exact (natDegree_C_mul_le ..).trans natDegree_mul_le

theorem density_degree [Nontrivial R] (he : e ≤ 1) (hp : P.Monic) (hq : Q.Monic) :
    (density e P Q).degree < (product e P Q).degree := by
  rw [degree_eq_natDegree (monic_product e hp hq).ne_zero,size e hp hq]
  apply (degree_lt_iff_coeff_zero ..).mpr
  intro i hi
  rw [← coeff_X_mul,density_X he,coeff_X_pow_mul',ite_eq_left (by omega)]
  exact coeff_eq_zero_of_natDegree_lt ((top_le ..).trans_lt (by omega))

theorem density_top (he : e ≤ 1) (hp : P.Monic) (hq : Q.Monic) :
    (X*density e P Q).coeff (e+(P.natDegree+Q.natDegree)) =
      (5:R)*P.natDegree-4*Q.natDegree+e := by
  rw [density_X he,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left,top,
    coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le (radial_le P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (radial_le Q),
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,radial_coeff,radial_coeff,
    coeff_natDegree,coeff_natDegree,hp,hq]
  ring

end J2.LogBlock
