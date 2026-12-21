module

public import J2.ThreeNinetyOne.Eleven.Deep
public import J2.ThreeNinetyOne.Eleven.Moments
public import J2.GD.Jet.Agree

/-! # The missing fifth coefficient after quadratic inversion -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j : ℕ}

open GD

variable [CharZero K]

/-- The logarithmic derivative of a power removes its own diagonal coefficient. -/
theorem diagonal_zero (q : K[X]) (k : ℕ) :
    (q^k*(q-GD.radial q)).coeff (k+1) = 0 := by
  have eq : GD.radial (q^(k+1)) = ((↑(k+1:ℕ)):K[X])*(q^k*GD.radial q) := by
    rw [GD.radial,derivative_pow,Nat.add_sub_cancel,GD.radial,map_natCast]
    ring
  have ee := congrArg (fun a : K[X] => a.coeff (k+1)) eq
  rw [GD.radial_coeff,← C_eq_natCast,coeff_C_mul] at ee
  have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k) :
    ((k+1:ℕ):K) ≠ 0) ee
  rw [mul_sub,coeff_sub,← pow_succ,he,sub_self]

/-- A monomial of degree at most four contributes zero to the fifth
coefficient after multiplication by the change of variables factor. -/
theorem fifth_monomial (hq : Agree 6 (q*r) 1) (hi : i ≤ 4) :
    ((X*r)^i*q^4*(q-GD.radial q)).coeff 5 = 0 := by
  have eq : (X*r)^i*q^4 = X^i*((q*r)^i*q^(4-i)) := by
    conv_lhs => rw [show q^4 = q^i*q^(4-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
    rw [mul_pow,mul_pow]
    ring
  rw [eq]
  have hh : Agree 6 (X^i*((q*r)^i*q^(4-i))*(q-GD.radial q))
      (X^i*(q^(4-i)*(q-GD.radial q))) := by
    have he := ((Agree.refl (X^i)).mul ((hq.pow i).mul (.refl (q^(4-i))))).mul
      (.refl (q-GD.radial q))
    simpa only [one_pow,one_mul,mul_assoc] using he
  rw [hh.coeff (by decide : 5 < 6),coeff_X_pow_mul',ite_eq_left (by omega),
    show 5-i = (4-i)+1 by omega]
  exact diagonal_zero q _

theorem fifth_comp (hq : Agree 6 (q*r) 1) (ht : t.natDegree ≤ 4) :
    (t.comp (X*r)*q^4*(q-GD.radial q)).coeff 5 = 0 := by
  rw [t.as_sum_range_C_mul_X_pow' (show t.natDegree < 5 by omega),sum_comp,
    Finset.sum_mul,Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hd := Finset.mem_range.mp hi
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_assoc (C _),mul_assoc (C _),coeff_C_mul,
    fifth_monomial hq (by omega),mul_zero]

def weight (b : K[X]) (z : K) := b^2-C z*X^2

/-- In the symmetric chart the common centre is b.  Its inverse coordinate
is X divided by the quadratic weight. -/
def missingMean (b : K[X]) (z : K) : Prop :=
  let F := weight b z
  (b*F^3*(F-GD.radial F)).coeff 5 = 0

theorem missing_of_arc (hu : Agree 6 (q*r) 1) (ht : t.natDegree ≤ 4)
    (he : Agree 6 (l*r) (t.comp (X*r))) :
    (l*q^3*(q-GD.radial q)).coeff 5 = 0 := by
  have hh : Agree 6 (l*q^3) (l*r*q^4) := by
    have hh := (Agree.refl (l*q^3)).mul hu.symm
    rw [mul_one,show l*q^3*(q*r) = l*r*q^4 by ring] at hh
    exact hh
  have hd := (hh.trans (he.mul (.refl (q^4)))).mul (.refl (q-GD.radial q))
  rw [hd.coeff (by decide : 5 < 6),fifth_comp hu ht]

theorem symmetric_mean (ht : t.natDegree ≤ 4)
    (hs : X^6 ∣ 1-l*(l-C δ*X)*r)
    (he : X^6 ∣ l*r-t.comp (X*r)) :
    missingMean (l-C (δ/2)*X) ((δ/2)^2) := by
  have hu : Agree 6 (weight (l-C (δ/2)*X) ((δ/2)^2)*r) 1 := by
    have hb : C δ = C (δ/2)+C (δ/2) := by rw [← map_add]; congr 1; ring
    have hw : weight (l-C (δ/2)*X) ((δ/2)^2) = l*(l-C δ*X) := by
      rw [weight,map_pow,hb]
      ring
    rw [hw]
    exact (show Agree 6 1 (l*(l-C δ*X)*r) from hs).symm
  have hd : (t-C (δ/2)*X).natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (max_le ht ((natDegree_C_mul_le _ _).trans (by simp)))
  have hf : Agree 6 (l*r) (t.comp (X*r)) := he
  apply missing_of_arc hu hd
  rw [sub_comp,mul_comp,C_comp,X_comp,sub_mul,mul_assoc (C (δ/2))]
  exact hf.sub (.refl _)

end J2.ThreeNinetyOne.Eleven
