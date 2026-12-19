module

public import J2.ThreeEightyFour.HalfQuotient

/-! # Integration by parts for the even quadratic shift and the cubic perturbation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {A B a b D E U V F G H f g s : K[X]} {u v w c d r z J : K} {i j k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem parts (ha : 2 ≤ A.natDegree) (h : Amplitude A (derivative U*B) v) :
    Amplitude (A^2) (U*(A*derivative B-derivative A*B)) (-v) := by
  have ht := (Amplitude.deriv ha (U*B)).sub h.extend
  rw [zero_sub] at ht
  apply ht.congr
  rw [derivative_mul]
  exact ⟨0,by ring⟩

omit [CharZero K] [IsAlgClosed K] in
theorem weight (h : Amplitude A (X^(j-1)*B) v) (c : K) :
    Amplitude A (derivative (C c*X^j)*B) (c*j*v) := by
  apply (h.scale (c*j)).congr
  rw [derivative_C_mul,derivative_pow,derivative_X,map_mul,map_natCast]
  exact ⟨0,by ring⟩

omit [CharZero K] [IsAlgClosed K] in
theorem even_shift (ha : 2 ≤ A.natDegree)
    (hl : j = 0 ∨ Amplitude A (X^(j-1)*B) v) (hr : Amplitude A (X^(j+1)*B) u)
    (r w : K) :
    Amplitude (A^2) (X^j*(C r+C w*X^2)*(A*derivative B-derivative A*B))
      (-(r*j*v+w*(j+2)*u)) := by
  apply parts ha
  have hh : Amplitude A (derivative (C r*X^j)*B) (r*j*v) := by
    rcases hl with rfl|ht
    · simp only [pow_zero,mul_one,derivative_C,zero_mul,Nat.cast_zero,mul_zero]
      exact Amplitude.small (by simpa using ha)
    exact weight ht _
  have hs := hh.add (weight (j := j+2) hr w)
  rw [Nat.cast_add,Nat.cast_ofNat] at hs
  apply hs.congr
  rw [show X^j*(C r+C w*X^2) = C r*X^j+C w*X^(j+2) by rw [pow_add]; ring,
    derivative_add,add_mul,sub_self]
  exact dvd_zero _

omit [IsAlgClosed K] in
theorem Rows.read_first (h : Rows A B a b D E V r w c d) (ha : 2 ≤ A.natDegree)
    (hl : Amplitude A (X^(j-1)*B) v) (hr : Amplitude A (X^(j+1)*B) u)
    (hm : Amplitude (A^2) (X^j*(A*b-a*B)) z) :
    z = -(r*j*v+(j+5/2)*w*u) := by
  have hp := even_shift ha (.inr hl) hr r w
  have he := hm.scale 2
  have heq : 2*z = 2*(-(r*j*v+w*(j+2)*u))-w*u := by
    apply he.unique
    apply ((hp.scale 2).sub (hr.extend.scale w)).congr
    refine ⟨-(2*C c*X^j),?_⟩
    rw [map_ofNat,pow_succ]
    linear_combination X^j*h.first_quotient
  linear_combination heq/2

/- Odd moments vanish, leaving only the linear and cubic coefficients of V. -/
omit [CharZero K] [IsAlgClosed K] in
theorem cubic_shift (ha : 2 ≤ A.natDegree) (hv : V.natDegree ≤ 3)
    (hl : j = 0 ∨ Amplitude A (X^(j-1)*B) 0)
    (hu : Amplitude A (X^j*B) u) (hz : Amplitude A (X^(j+1)*B) 0)
    (hr : Amplitude A (X^(j+2)*B) v) :
    Amplitude (A^2) (X^j*V*(A*derivative B-derivative A*B))
      (-(V.coeff 1*(j+1)*u+V.coeff 3*(j+3)*v)) ∧
    Amplitude A (X^j*derivative V*B) (V.coeff 1*u+3*V.coeff 3*v) := by
  have he : V = C (V.coeff 0)+C (V.coeff 1)*X+C (V.coeff 2)*X^2+C (V.coeff 3)*X^3 := by
    simpa [Finset.sum_range_succ] using V.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  constructor
  · apply parts ha
    have hh : Amplitude A (derivative (C (V.coeff 0)*X^j)*B) 0 := by
      rcases hl with rfl|ht
      · rw [pow_zero,mul_one,derivative_C,zero_mul]; exact Amplitude.small (by simpa using ha)
      simpa only [mul_zero] using weight ht (V.coeff 0)
    have hs := ((hh.add (weight (j := j+1) hu (V.coeff 1))).add
      (weight (j := j+2) hz (V.coeff 2))).add (weight (j := j+3) hr (V.coeff 3))
    simp only [zero_add,mul_zero,add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hs
    apply hs.congr
    have hq : X^j*V = C (V.coeff 0)*X^j+C (V.coeff 1)*X^(j+1)+
        C (V.coeff 2)*X^(j+2)+C (V.coeff 3)*X^(j+3) := by
      rw [pow_add,pow_add,pow_add,pow_one]
      linear_combination X^j*he
    rw [hq]
    simp only [derivative_add,add_mul,sub_self,dvd_zero]
  have hs := ((hu.scale (V.coeff 1)).add (hz.scale (2*V.coeff 2))).add
    (hr.scale (3*V.coeff 3))
  rw [mul_zero,add_zero] at hs
  apply hs.congr
  have hd := congrArg derivative he
  rw [hd]
  simp only [derivative_add,derivative_C_mul,derivative_C,derivative_X,derivative_pow,
    map_mul,map_ofNat,pow_add]
  norm_num [map_ofNat]
  exact ⟨0,by ring⟩

set_option maxHeartbeats 650000 in
omit [IsAlgClosed K] in
theorem Rows.read_second {p q : K} (h : Rows A B a b D E V r w c d)
    (ha : A.natDegree = 46) (hb : B.natDegree = 69) (hj : j ≤ 4)
    (hl : j = 0 ∨ Amplitude A (X^(j-1)*B) 0)
    (hu : Amplitude A (X^j*B) u) (hz : Amplitude A (X^(j+1)*B) 0)
    (hr : Amplitude A (X^(j+2)*B) v)
    (hp : j = 0 ∨ Amplitude (A^2) (X^(j-1)*(A*b-a*B)) p)
    (hq : Amplitude (A^2) (X^(j+1)*(A*b-a*B)) q)
    (hm : Amplitude (A^3) (X^j*secondNumerator A B a b D E) z) :
    2*z = -(r*j*p+w*(j+2)*q+V.coeff 1*(j+4/3)*u+V.coeff 3*(j+4)*v) := by
  have hn : A ≠ 0 := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  have hd : 2 ≤ (A^2).natDegree := by rw [natDegree_pow,ha]; decide
  have hf := even_shift hd hp hq r w
  obtain ⟨hv,hw⟩ := cubic_shift (by omega : 2 ≤ A.natDegree) h.degree hl hu hz hr
  have hh : Amplitude (A^2) (X^j*B) 0 := by
    apply Amplitude.small
    rw [natDegree_pow,ha]
    have := natDegree_mul_le (p := X^j) (q := B)
    rw [natDegree_X_pow,hb] at this
    omega
  have ht := (((hf.scale 6).add (hv.extend.scale 6)).sub (hw.extend.extend.scale 2)).sub
    (hh.extend.scale (2*d))
  have hs := (hm.multiply hn).scale 12
  rw [← pow_succ',show 3+1 = 2*2 by rfl,pow_mul] at hs
  have he := hs.unique (ht.congr (V := C 12*(A*(X^j*secondNumerator A B a b D E))) (by
    simp only [map_mul,map_ofNat,derivative_pow]
    norm_num [map_ofNat]
    have h₂ := h.second_quotient
    simp only [derivative_sub,derivative_mul] at h₂ ⊢
    exact ⟨0,by linear_combination A*X^j*h₂⟩))
  linear_combination he/6

end J2.ThreeEightyFour.Half
