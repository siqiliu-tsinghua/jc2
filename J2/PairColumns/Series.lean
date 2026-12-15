module

public import J2.Residue.AtFace
public import J2.Residue.LinearWeight

/-! # Simultaneous expansions of rational moments at a horizontal place -/

@[expose] public section
noncomputable section
namespace J2.PairColumns
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q U V H T R : Plane K} {z J : K} {f A : K[X]}
    {r s g M B u v D c k m e N i j : ℕ}

/-- Keep the same face coordinates for tests of every degree in Y. -/
def Series (P Q U V : Plane K) (m u v e : ℕ) : Prop :=
  ∀ {A : K[X]} {R : Plane K} {j N : ℕ}, 0 < N →
    Fraction P (y K^j*Q) m A R → ∃ T W,
      Piece U (y K^j*V) T W m N ∧
      Expansion (expand K v (slice R (m-1))) (expand K v (A*slice P m))
        (slice W (m-1)) (e+u*j) N

theorem series_character [CharZero K] (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < r*B) (he : s*D+u = r*D+e) :
    ∃ U V J, Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Cover.Character u v (r*D) U ∧
      (∀ j : ℕ, Cover.Character u v (j*u+s*D) (y K^j*V)) ∧
      Series P Q U V (r*B) u v e := by
  obtain ⟨a,b,J,ha,hb,hf⟩ := Cover.face_coordinates h
  refine ⟨_,_,_,hf,Cover.from_mixed h.edge.pos h.leading_left.bound a,?_,?_⟩
  · intro j
    have hy := (bound_y K (mixed u v)).pow j
    have hq : Bound (mixed u v) (y K^j*Q) (↑(j*u+s*D:ℕ)) := by
      simpa only [Nat.cast_add,Nat.cast_mul,mixed_one] using hy.mul h.leading_right.bound
    have hs := Cover.from_mixed h.edge.pos hq b
    have hh : (↑(j*u+s*D:ℕ):ℤ) = j*(mixed u v) 1+↑(s*D:ℕ) := by simp
    conv at hs =>
      arg 4
      rw [hh,hy.reindex_mul h.leading_right.bound,reindex_ypow,
        mul_left_comm (MvPolynomial.C b)]
    exact hs
  intro A R j N hN hr
  have ht : (slice (MvPolynomial.C a*reindex (mixed u v) (↑(r*D:ℕ)) 1 P)
      (r*B)).eval 0 = 1 := by
    rw [slice_border,hf.first,← (show ((GD.unitLeading (col H))^r).natDegree = r*B by
      rw [natDegree_pow,hf.degree]),coeff_natDegree,(hf.monic.pow r).leadingCoeff]
  have hy := (bound_y K (mixed u v)).pow j
  have hq : Bound (mixed u v) (y K^j*Q) (↑(j*u+s*D:ℕ)) := by
    simpa only [Nat.cast_add,Nat.cast_mul,mixed_one] using hy.mul h.leading_right.bound
  obtain ⟨T,W,hw,_,hx⟩ := hr.cover hp hm h.edge.pos h.leading_left.bound hq ha hb
    (e := e+u*j) (by rw [mul_comm j]; omega) hN (ht.trans_ne one_ne_zero)
  have hh : (↑(j*u+s*D:ℕ):ℤ) = j*(mixed u v) 1+↑(s*D:ℕ) := by simp
  rw [hh,hy.reindex_mul h.leading_right.bound,reindex_ypow,
    mul_left_comm (MvPolynomial.C b)] at hw
  exact ⟨T,W,hw,hx⟩

theorem series [CharZero K] (h : Branch P Q H z g r s M B u v D c k)
    (hp : Top (axis 1) P (↑(r*B:ℕ))) (hm : 0 < r*B) (he : s*D+u = r*D+e) :
    ∃ U V J, Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Series P Q U V (r*B) u v e := by
  obtain ⟨U,V,J,ht,_,_,hr⟩ := series_character h hp hm he
  exact ⟨U,V,J,ht,hr⟩

/-- An initial string of zero coefficients bounds the pole even if no
nonzero coefficient has been read yet. -/
theorem pole {r d W : K[X]} (h : Expansion r d W e N)
    (hd : d ≠ 0) (hr : r ≠ 0) (hi : i ≤ N) (hw : X^i ∣ W) :
    d.rootMultiplicity 0+i ≤ r.rootMultiplicity 0+e := by
  obtain ⟨U,S,c,_,hu,he,ht⟩ := h.data
  have hU : U ≠ 0 := fun h => hu (by rw [h,eval_zero])
  have hx := pow_ne_zero e (X_ne_zero (R := K))
  have hs : S ≠ 0 := right_ne_zero_of_mul (he ▸ mul_ne_zero (mul_ne_zero hx hr) hU)
  have hj := xt_of_dvd hs ((dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hw (C c)) U)).mp
    ((pow_dvd_pow X hi).trans ht))
  have he' := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul (mul_ne_zero hx hr) hU,natTrailingDegree_mul hx hr,
    natTrailingDegree_X_pow,xt_zero hu,natTrailingDegree_mul hd hs] at he'
  rw [row_order_zero,row_order_zero]
  omega

theorem zero {d W : K[X]} (h : Expansion 0 d W e N) (hd : d ≠ 0) :
    X^N ∣ W := by
  obtain ⟨U,S,c,hc,hu,he,ht⟩ := h.data
  rw [mul_zero,zero_mul,eq_comm] at he
  rw [(mul_eq_zero.mp he).resolve_left hd,zero_sub,dvd_neg,← mul_assoc] at ht
  have ha := coprime_linear (show (U*C c).eval 0 ≠ 0 by
    rw [eval_mul,eval_C]; exact mul_ne_zero hu hc)
  rw [map_zero,sub_zero] at ha
  exact ha.pow_left.dvd_of_dvd_mul_left ht

end J2.PairColumns
