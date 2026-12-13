module

public import J2.Local.Bracket

/-! # Exact local Jacobian source terms for both changes of variables -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight} {R S u v a b : ℤ}

theorem Bound.reindex_external (hp : Bound w P R) (i : Fin 2) (E : ℤ) :
    J2.radial (E+R) (reindex w R i P) =
    reindex w R i ((E:Plane K)*P + weightedEuler w P) := by
  rw [map_add,reindex_int_mul,← hp.reindex_radial,J2.radial,J2.radial,Int.cast_add]
  ring

theorem Bound.external (hp : Bound w P R) (E : ℤ) :
    Bound w ((E:Plane K)*P + weightedEuler w P) R := by
  rw [← map_intCast (C : K →+* Plane K)]
  exact (hp.C_mul _).add hp.euler

theorem Bound.reindex_bracket (hp : Bound w P R) (hq : Bound w Q S) (i : Fin 2) (E F : ℤ) :
    J2.localJac (E+R) (F+S) (reindex w R i P) (reindex w S i Q) =
      reindex w (R+S-w i) i
        (((E:Plane K)*P + weightedEuler w P) * pderiv i Q -
          pderiv i P * ((F:Plane K)*Q + weightedEuler w Q)) := by
  rw [J2.localJac,hp.reindex_external,hq.reindex_external,reindex_partial,reindex_partial,
    ← (hp.external E).reindex_mul (hq.partial i),← (hp.partial i).reindex_mul (hq.external F),
    show R+(S-w i) = R+S-w i by omega,show R-w i+S = R+S-w i by omega,map_sub]

theorem reindex_mixed (hp : Bound (mixed u v) P R) (hq : Bound (mixed u v) Q S) :
    localJac R S (reindex (mixed u v) R 0 P) (reindex (mixed u v) S 0 Q) =
      reindex (mixed u v) (R+S+v) 0 (-(u:Plane K)*y K*jac P Q) := by
  have he := hp.reindex_bracket hq 0 0 0
  rw [zero_add,zero_add,mixed_zero,sub_neg_eq_add] at he
  rw [he]
  congr 1
  simp only [Int.cast_zero,zero_mul,zero_add,weightedEuler,mixed_zero,mixed_one,jac]
  ring

theorem initial_source (hp : Bound (mixed u v) P R) (hq : Bound (mixed u v) Q S)
    {d : K} (hj : jac P Q = C d) :
    localJac R S (reindex (mixed u v) R 0 P) (reindex (mixed u v) S 0 Q) =
      C (-(u:K)*d) * x K^(R+S-(u-v)).toNat := by
  have hy : -(u:Plane K)*y K*C d =
      monomial (idx 0 1) (-(u:K)*d) := by
    rw [monomial_pair,idx_left,idx_right,pow_zero,pow_one,one_mul,map_mul,map_neg,map_intCast]
    ring
  rw [reindex_mixed hp hq,hj,hy,reindex_term,wt_mixed,idx_left,idx_right,Nat.cast_zero,
    Nat.cast_one,mul_zero,sub_zero,mul_one,pow_zero,mul_one,
    show R+S+v-u = R+S-(u-v) by omega]

/-- X ↦ X^b and Y ↦ X^a Y, with the top powers of X removed. -/
def inward (a b : ℤ) : Weight := dir (-b) (-a)

@[simp] theorem inward_zero (a b : ℤ) : inward a b 0 = -b := rfl
@[simp] theorem inward_one (a b : ℤ) : inward a b 1 = -a := rfl

theorem wt_inward (a b : ℤ) (m : Exponent) :
    wt (inward a b) m = -(b*m 0+a*m 1) := by simp [wt_pair]; ring

theorem reindex_inward (hp : Bound (inward a b) P R) (hq : Bound (inward a b) Q S)
    (E F : ℤ) :
    localJac (b*E+R) (b*F+S) (reindex (inward a b) R 1 P) (reindex (inward a b) S 1 Q) =
      reindex (inward a b) (R+S+a) 1 ((b:Plane K)*localJac E F P Q) := by
  rw [hp.reindex_bracket hq,inward_one,sub_neg_eq_add]
  congr 1
  simp only [weightedEuler,inward_zero,inward_one,Int.cast_neg,Int.cast_mul,localJac,radial]
  ring

theorem inward_source (hp : Bound (inward a b) P R) (hq : Bound (inward a b) Q S)
    {E F : ℤ} {d : K} {n : ℕ} (hj : localJac E F P Q = C d * x K^n) :
    localJac (b*E+R) (b*F+S) (reindex (inward a b) R 1 P) (reindex (inward a b) S 1 Q) =
      C ((b:K)*d) * x K^(R+S+a+b*n).toNat := by
  have hx : (b:Plane K)*(C d * x K^n) =
      monomial (idx n 0) ((b:K)*d) := by
    rw [monomial_pair,idx_left,idx_right,pow_zero,mul_one,map_mul,map_intCast,mul_assoc]
  rw [reindex_inward hp hq,hj,hx,reindex_term,wt_inward,idx_left,idx_right,pow_zero,
    mul_one,Nat.cast_zero,mul_zero,add_zero,sub_neg_eq_add]

end J2
