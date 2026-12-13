module

public import J2.LogDerivative

/-!
# Clearing the denominator of the weighted auxiliary polynomial

At the last step of the elimination, the two equations are [A,T] = B and
[A,B] = 0.  The formal candidate L = AT/B solves [A,L] = A.  To prove it
is a polynomial we clear the logarithmic derivatives of A^c D^a, where
D is the reduced denominator of AT/B, a is the weight of A and c is the
sum of the two coordinate weights.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

variable {K : Type*} {w : Weight} {a n d c : ℤ}

/-- Contraction of the Euler vector field with the area form. -/
def flux (K : Type*) [CommRing K] (w : Weight) (i : Fin 2) : Plane K :=
  if i = 0 then -(w 1 : Plane K) * y K else (w 0 : Plane K) * x K

theorem euler_cross [CommRing K] {A N : Plane K}
    (hA : IsWeightedHomogeneous w A a) (hN : IsWeightedHomogeneous w N n)
    (i : Fin 2) :
    (a : Plane K) * A * pderiv i N - (n : Plane K) * N * pderiv i A =
      flux K w i * jac A N := by
  rw [← euler hA, ← euler hN]
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl | rfl <;> simp [flux, jac] <;> ring

section
variable [Field K] {A N D B T : Plane K}

theorem cleared_jac (hb : B ≠ 0) (he : N * B = A * T * D)
    (ht : jac A T = B) (hj : jac A B = 0) :
    D * jac A N - N * jac A D = A * D^2 := by
  have h := congrArg (jac A) he
  rw [jac_mul_right, hj, mul_zero, zero_add, jac_mul_right, jac_mul_right,
    ht, jac_self, mul_zero, add_zero] at h
  apply mul_left_cancel₀ hb
  calc
    _ = D * (B * jac A N) - (N * B) * jac A D := by ring
    _ = _ := by rw [h, he]; ring

theorem cleared_cross
    (hA : IsWeightedHomogeneous w A a) (hN : IsWeightedHomogeneous w N n)
    (hD : IsWeightedHomogeneous w D d) (he : c = n-d)
    (hj : D * jac A N - N * jac A D = A * D^2) (i : Fin 2) :
    N * ((a : Plane K) * A * pderiv i D + (c : Plane K) * D * pderiv i A) =
      A * D * ((a : Plane K) * pderiv i N - flux K w i * D) := by
  rw [he, Int.cast_sub]
  calc
    _ = A * D * ((a : Plane K) * pderiv i N) -
        (D * ((a : Plane K) * A * pderiv i N - (n : Plane K) * N * pderiv i A) -
         N * ((a : Plane K) * A * pderiv i D - (d : Plane K) * D * pderiv i A)) := by ring
    _ = A * D * ((a : Plane K) * pderiv i N) -
        flux K w i * (D * jac A N - N * jac A D) := by
      rw [euler_cross hA hN, euler_cross hA hD]
      ring
    _ = _ := by rw [hj]; ring

variable [CharZero K]

theorem denominator_isUnit (ha : 0 < a) (hc : 0 ≤ c) (h₁ : A ≠ 0) (h₂ : D ≠ 0)
    (hA : IsWeightedHomogeneous w A a) (hN : IsWeightedHomogeneous w N n)
    (hD : IsWeightedHomogeneous w D d) (he : c = n-d)
    (hj : D * jac A N - N * jac A D = A * D^2) (hr : IsRelPrime N D) :
    IsUnit D := by
  have hl : ClearsLog (A ^ c.toNat * D ^ a.toNat) N := by
    apply clearsLog_product h₁ h₂
    intro i
    refine ⟨(a.toNat : Plane K) * pderiv i N - flux K w i * D, ?_⟩
    have hh := cleared_cross hA hN hD he hj i
    rw [← Int.toNat_of_nonneg ha.le, ← Int.toNat_of_nonneg hc] at hh
    simpa only [Int.cast_natCast] using hh
  have hd := hl.dvd_pow (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂))
  have hdiv := dvd_mul_of_dvd_right
    (dvd_pow_self D (show a.toNat ≠ 0 by omega)) (A ^ c.toNat)
  exact hr.symm.pow_right.isUnit_of_dvd (hdiv.trans hd)

/-- A polynomial solution has all the irreducible factors of A when the
weight of the solution is nonzero. -/
theorem clearsLog_of_eigen (hA : IsWeightedHomogeneous w A a)
    (hN : IsWeightedHomogeneous w N n) (hn : n ≠ 0) (hj : jac A N = A) :
    ClearsLog A N := by
  intro i
  have hu : IsUnit (n : Plane K) := by
    rw [← map_intCast (C : K →+* Plane K)]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn : (n : K) ≠ 0)).map _
  apply hu.dvd_mul_left.mp
  refine ⟨(a : Plane K) * pderiv i N - flux K w i, ?_⟩
  have he := euler_cross hA hN i
  rw [hj] at he
  calc
    _ = (a : Plane K) * A * pderiv i N - ((a : Plane K) * A * pderiv i N -
        (n : Plane K) * N * pderiv i A) := by ring
    _ = _ := by rw [he]; ring

theorem polynomial_of_stop {t b : ℤ}
    (ha : 0 < a) (hc : 0 ≤ c) (he : b = a+t-c)
    (h₁ : A ≠ 0) (h₂ : T ≠ 0) (h₃ : B ≠ 0)
    (hA : IsWeightedHomogeneous w A a) (hT : IsWeightedHomogeneous w T t)
    (hB : IsWeightedHomogeneous w B b)
    (ht : jac A T = B) (hj : jac A B = 0) :
    ∃ L : Plane K, IsWeightedHomogeneous w L c ∧ jac A L = A := by
  obtain ⟨N,D,E,hr,hen,hed⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (A*T) (mul_ne_zero h₁ h₂) B
  have hn : E*N ≠ 0 := hen.symm ▸ mul_ne_zero h₁ h₂
  have hd : E*D ≠ 0 := hed.symm ▸ h₃
  have h₄ := left_ne_zero_of_mul hn
  obtain ⟨e,n,hen',hE,hN⟩ := homogeneous_factors h₄ (right_ne_zero_of_mul hn)
    (show IsWeightedHomogeneous w (E*N) (a+t) by rw [hen]; exact hA.mul hT)
  have hD := homogeneous_quotient h₄ (right_ne_zero_of_mul hd)
    (show IsWeightedHomogeneous w (E*D) b by rw [hed]; exact hB) hE
  have hcross : N * B = A * T * D := by rw [← hed, ← hen]; ring
  have hu := denominator_isUnit ha hc h₁ (right_ne_zero_of_mul hd) hA hN hD
    (by omega) (cleared_jac h₃ hcross ht hj) hr
  have hdiv : B ∣ A*T := by rw [← hen, ← hed]; exact mul_dvd_mul_left E hu.dvd
  obtain ⟨L,hL⟩ := hdiv
  have hnL : L ≠ 0 := right_ne_zero_of_mul (hL ▸ mul_ne_zero h₁ h₂ : B * L ≠ 0)
  have hhom := hA.mul hT
  rw [hL] at hhom
  have hL' := homogeneous_quotient h₃ hnL hhom hB
  rw [show a+t-b = c by omega] at hL'
  refine ⟨L, hL', mul_left_cancel₀ h₃ ?_⟩
  have h := congrArg (jac A) hL
  rw [jac_mul_right, ht, jac_self, mul_zero, add_zero, jac_mul_right,
    hj, mul_zero, add_zero] at h
  exact h.symm.trans (mul_comm A B)

end
end J2
