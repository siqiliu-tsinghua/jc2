module

public import J2.Auxiliary

/-!
# Reaching the leading equation with a fixed inhomogeneous source

Only the multiplier T of R needs to commute on the face. This also
works when the sum of the two weights is negative.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] [CharZero K] {w : Weight} {a b t e : ℤ}
  {P Q V R T : Plane K}

theorem stop_factor (hp : Top w P a) (ha : 0 < a) (hr : Top w R e)
    (hv : Top w V t) (ht : Top w T b) (he : jac P V = T*R)
    (hj : jac (face w a P) (face w b T) = 0) :
    ∃ (U S : Plane K) (u d : ℤ), a+u-w 0-w 1 = d+e ∧
      IsWeightedHomogeneous w U u ∧ IsWeightedHomogeneous w S d ∧
      U ≠ 0 ∧ S ≠ 0 ∧ jac (face w a P) U = S*face w e R ∧ jac (face w a P) S = 0 := by
  induction hn : (a+t-w 0-w 1-(b+e)).toNat using Nat.strong_induction_on
    generalizing V t T b with
  | h n ih =>
    have hJ := ht.mul hr
    rw [← he] at hJ
    rcases (hJ.le (hp.bound.jac hv.bound)).eq_or_lt with hstop|hgap
    · refine ⟨_,_,_,_,hstop.symm,homogeneous_face w t V,homogeneous_face w b T,
        hv.ne,ht.ne,?_,hj⟩
      rw [← hp.bound.face_jac hv.bound,← hstop,he,ht.bound.face_mul hr.bound]
    have hc : jac (face w a P) (face w t V) = 0 := by
      rw [← hp.bound.face_jac hv.bound]
      exact hJ.bound.face_zero hgap
    obtain ⟨r,s,c,hr',he',hc'⟩ := commuting_relation hp hv ha hc
    let U := V^r - C c * P^s
    let S := C (r:K) * (V^(r-1)*T)
    have hdrop : Bound w U (r*t-1) := by
      have hh := (hp.bound.pow s).C_mul c
      rw [← he'] at hh
      apply ((hv.bound.pow r).sub hh).drop
      rw [map_sub,hv.bound.face_pow,face_C_mul,he',hp.bound.face_pow,hc',sub_self]
    have hU : jac P U = S*R := by
      simp only [U,S,jac_sub_right,jac_C_mul_right,jac_pow_right,jac_self,mul_zero,
        sub_zero,map_natCast,mul_assoc,he]
    have hd : Top w S ((↑(r-1):ℤ)*t+b) :=
      ((hv.pow (r-1)).mul ht).C_mul (Nat.cast_ne_zero.mpr hr'.ne')
    have hu' : jac P U ≠ 0 := hU.symm ▸ mul_ne_zero hd.nonzero hr.nonzero
    obtain ⟨u,hu⟩ := top_exists w (nonzero_of_jac_ne hu')
    refine ih _ ?_ hu hd hU ?_ rfl
    · have hx : (↑(r-1):ℤ)*t = (r:ℤ)*t - t := by
        rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,sub_mul,one_mul]
      have := hu.le hdrop
      omega
    · unfold S
      rw [face_C_mul,(hv.bound.pow _).face_mul ht.bound,hv.bound.face_pow]
      rw [jac_C_mul_right,jac_mul_right,jac_pow_right,hc,hj]
      simp

end J2
