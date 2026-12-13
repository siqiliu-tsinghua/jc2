module

public import J2.Residue.Column

/-! # Comparing the same rational residue in two charts -/

@[expose] public section
noncomputable section
namespace J2.Residue

variable {K : Type*} [Field K] {P Q U V R S : Plane K} {A D : Polynomial K}
  {m E F u e N : ℕ} {a b z : K}

open MvPolynomial in
theorem Fraction.cross (h : Fraction P Q m A R)
    (g : Fraction (C a*P) (C b*Q) m D S) (hp : Top (axis 1) P m) :
    Polynomial.C b*D*slice R (m-1) = A*slice S (m-1) := by
  obtain ⟨L,hL⟩ := h.data
  obtain ⟨M,hM⟩ := g.data
  have he : along (Polynomial.C b*D)*R-along A*S =
      P*(C a*along A*M-C b*along D*L) := by
    rw [map_mul,along_C]
    linear_combination -(C b*along D)*hL + along A*hM
  have hv : C a*along A*M-C b*along D*L = 0 := by
    by_contra hn
    obtain ⟨d,hd⟩ := top_exists (axis 1) hn
    have hh : Low (along (Polynomial.C b*D)*R-along A*S) m :=
      (((along_bound _).mul h.low).mono (by omega)).sub (((along_bound _).mul g.low).mono (by omega))
    rw [he] at hh
    have := (hp.mul hd).le hh
    obtain ⟨i,_,hi⟩ := hd.realized
    rw [wt_axis] at hi
    omega
  rw [hv,mul_zero,sub_eq_zero] at he
  rw [← slice_along_mul,he,slice_along_mul]

open Polynomial

theorem Fraction.translate (h : Fraction P Q m A R) (t : K) :
    Fraction (translateX t P) (translateX t Q) m (A.comp (X+C t)) (translateX t R) := by
  obtain ⟨L,hL⟩ := h.data
  exact ⟨h.low.translateX_y t,translateX t L,by rw [← translateX_along,← map_mul,hL,map_add,map_mul]⟩

/-- In the column, multiply the original rational function by X^e.
The normalization of the two inputs may contribute a nonzero scalar. -/
theorem Fraction.column_cross (h : Fraction P Q m A R) (g : Fraction U V m D S)
    (hp : Top (axis 1) P m) (hm : 0 < m) (hu : Bound (axis 1) U m)
    (hU : scaleY (X^u) (subst (x K) (moveY (C z)) U) = x K^E*(MvPolynomial.C a*P))
    (hV : scaleY (X^u) (subst (x K) (moveY (C z)) V) = x K^F*(MvPolynomial.C b*Q))
    (he : F+u = E+e) :
    X^e*(slice R (m-1))*(C b*(D*slice U m)) =
      (A*slice P m)*(C a*slice S (m-1)) := by
  have hs : Bound (axis 1) S (↑(m-1:ℕ)) := g.low.mono (by omega)
  have hh := h.cross ((g.move _).scale hU hV) hp
  rw [slice_scaleY,hs.slice_moveY,← pow_mul] at hh
  have ht := congrArg (fun W => slice W m) hU
  rw [slice_scaleY,hu.slice_moveY,← pow_mul,slice_x_pow_mul,slice_scale] at ht
  have hpow : X^(u*(m-1))*X^u = (X:Polynomial K)^(u*m) := by
    rw [← pow_add,← Nat.mul_succ,show (m-1).succ = m by omega]
  apply mul_left_cancel₀ (pow_ne_zero E (X_ne_zero (R := K)))
  calc
    _ = X^u * (C b*(D*X^F)*slice R (m-1)) * slice U m := by
      rw [← mul_assoc,← mul_assoc (X^E) (X^e),← pow_add,← he,pow_add]; ring
    _ = A * slice S (m-1) * (X^(u*m)*slice U m) := by rw [hh,← hpow]; ring
    _ = _ := by rw [ht]; ring

/-- A finite expansion at the origin, with the power of X and scalar
introduced by a column change kept separate. -/
structure Expansion (r d W : Polynomial K) (e N : ℕ) : Prop where
  data : ∃ (U S : Polynomial K) (c : K), c ≠ 0 ∧ U.eval 0 ≠ 0 ∧
    X^e*r*U = d*S ∧ X^N ∣ S-U*(C c*W)

theorem Fraction.column (h : Fraction P Q m A R)
    (hp : Top (axis 1) P m) (hm : 0 < m) (hu : Bound (axis 1) U m)
    (hU : scaleY (X^u) (subst (x K) (moveY (C z)) U) = x K^E*(MvPolynomial.C a*P))
    (hV : scaleY (X^u) (subst (x K) (moveY (C z)) V) = x K^F*(MvPolynomial.C b*Q))
    (ha : a ≠ 0) (hb : b ≠ 0) (he : F+u = E+e)
    (ht : (slice U m).eval 0 = 1) (hN : 0 < N) :
    ∃ B W, Piece U V B W m N ∧ border B = border U ∧
      Expansion (slice R (m-1)) (A*slice P m) (slice W (m-1)) e N := by
  obtain ⟨d,hV'⟩ := bound_exists V (axis 1)
  obtain ⟨k,S,g⟩ := fraction hu hm hV'
  obtain ⟨B,W,hw,hb',hdiv⟩ := g.jet hu hm (ht.trans_ne one_ne_zero) hV' hN
  rw [ht,map_one,one_mul] at hb'
  refine ⟨B,W,hw,hb'.symm,⟨_,_,a/b,div_ne_zero ha hb,?_,h.column_cross g hp hm hu hU hV he,?_⟩⟩
  · simpa [ht] using hb
  convert dvd_mul_of_dvd_right hdiv (C a) using 1
  have hx : C b*C (a/b) = C a := by rw [← map_mul,mul_div_cancel₀ _ hb]
  linear_combination -((slice U m)^k*slice U m*slice W (m-1))*hx

end J2.Residue
