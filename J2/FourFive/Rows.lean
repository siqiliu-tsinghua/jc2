module

public import J2.FourFive.Basis

/-! # All coefficients of the transformed Jacobian

Write S = Y² + u(X). Row i is the even or odd coefficient of S^i,
after cancelling a common factor X^(49-6i).
-/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Light Polynomial
variable {K : Type*} [Field K] {F : Form K} {G : Polynomial K} {j : K}

structure Rows (F : Form K) (G : Polynomial K) (j : K) : Prop where
  o7 : 8*derivative F.a = 0
  o6 : 8*derivative F.b - 10*derivative F.p = 0
  e5 : 24*C F.l*X^5 - 30*C F.s*X^5 = 0
  o5 : 4*derivative F.a*F.p + 8*derivative F.c - 8*derivative F.p*F.a - 10*derivative F.q = 0
  e4 : derivative F.a*C F.s*X^6 + 8*derivative F.m*X^6 - 4*derivative F.u*C F.l + 5*derivative F.u*C F.s - 24*F.a*C F.s*X^5 + 24*F.m*X^5 = 0
  o4 : 2*derivative F.a*F.q + 4*derivative F.b*F.p + 8*derivative F.d - 6*derivative F.p*F.b - 8*derivative F.q*F.a - 10*derivative F.r = 0
  e3 : derivative F.b*C F.s*X^6 - 8*derivative F.m*F.u - 3*derivative F.p*C F.l*X^6 + 4*derivative F.u*F.a*C F.s - 4*derivative F.u*F.m - 18*F.b*C F.s*X^5 + 12*C F.l*F.p*X^5 = 0
  o3 : 2*derivative F.b*F.q + 4*derivative F.c*F.p + 8*derivative F.e - 4*derivative F.p*F.c - 6*derivative F.q*F.b - 8*derivative F.r*F.a = 0
  e2 : derivative F.c*C F.s*X^6 + 4*derivative F.m*F.p*X^6 + 2*derivative F.p*C F.l*F.u - derivative F.p*F.m*X^6 - 3*derivative F.q*C F.l*X^6 + 3*derivative F.u*F.b*C F.s - 2*derivative F.u*C F.l*F.p - 12*F.c*C F.s*X^5 + 6*C F.l*F.q*X^5 + 12*F.m*F.p*X^5 = 0
  o2 : 2*derivative F.c*F.q + 4*derivative F.d*F.p - 2*derivative F.p*F.d - 4*derivative F.q*F.c - 6*derivative F.r*F.b = 0
  e1 : derivative F.d*C F.s*X^6 - 4*derivative F.m*F.p*F.u + 2*derivative F.m*F.q*X^6 + 2*derivative F.q*C F.l*F.u - derivative F.q*F.m*X^6 - 3*derivative F.r*C F.l*X^6 + 2*derivative F.u*F.c*C F.s - derivative F.u*C F.l*F.q - 2*derivative F.u*F.m*F.p - 6*F.d*C F.s*X^5 + 3*G*C j*X^6 + 6*F.m*F.q*X^5 = 0
  o1 : 2*derivative F.d*F.q + 4*derivative F.e*F.p - 2*derivative F.q*F.d - 4*derivative F.r*F.c - C j*X^6 - 6*C F.l*C F.s*X^5 = 0
  e0 : derivative F.e*C F.s*X^6 - 2*derivative F.m*F.q*F.u + 2*derivative F.r*C F.l*F.u - derivative F.r*F.m*X^6 + derivative F.u*F.d*C F.s - derivative F.u*F.m*F.q + G^3*C j - 3*G*C j*F.u = 0
  o0 : 2*derivative F.e*F.q + derivative F.m*C F.s*X^6 - 2*derivative F.r*F.d + derivative F.u*C F.l*C F.s - 3*G^2*C j + C j*F.u = 0

def expansion (F : Form K) (G : Polynomial K) (j : K) : Plane K :=
    rowTerm 49 (derivative F.e*C F.s*X^6 - 2*derivative F.m*F.q*F.u + 2*derivative F.r*C F.l*F.u - derivative F.r*F.m*X^6 + derivative F.u*F.d*C F.s - derivative F.u*F.m*F.q + G^3*C j - 3*G*C j*F.u)
      (2*derivative F.e*F.q + derivative F.m*C F.s*X^6 - 2*derivative F.r*F.d + derivative F.u*C F.l*C F.s - 3*G^2*C j + C j*F.u) +
    (rowTerm 43 (derivative F.d*C F.s*X^6 - 4*derivative F.m*F.p*F.u + 2*derivative F.m*F.q*X^6 + 2*derivative F.q*C F.l*F.u - derivative F.q*F.m*X^6 - 3*derivative F.r*C F.l*X^6 + 2*derivative F.u*F.c*C F.s - derivative F.u*C F.l*F.q - 2*derivative F.u*F.m*F.p - 6*F.d*C F.s*X^5 + 3*G*C j*X^6 + 6*F.m*F.q*X^5)
      (2*derivative F.d*F.q + 4*derivative F.e*F.p - 2*derivative F.q*F.d - 4*derivative F.r*F.c - C j*X^6 - 6*C F.l*C F.s*X^5) +
    (rowTerm 37 (derivative F.c*C F.s*X^6 + 4*derivative F.m*F.p*X^6 + 2*derivative F.p*C F.l*F.u - derivative F.p*F.m*X^6 - 3*derivative F.q*C F.l*X^6 + 3*derivative F.u*F.b*C F.s - 2*derivative F.u*C F.l*F.p - 12*F.c*C F.s*X^5 + 6*C F.l*F.q*X^5 + 12*F.m*F.p*X^5)
      (2*derivative F.c*F.q + 4*derivative F.d*F.p - 2*derivative F.p*F.d - 4*derivative F.q*F.c - 6*derivative F.r*F.b) +
    (rowTerm 31 (derivative F.b*C F.s*X^6 - 8*derivative F.m*F.u - 3*derivative F.p*C F.l*X^6 + 4*derivative F.u*F.a*C F.s - 4*derivative F.u*F.m - 18*F.b*C F.s*X^5 + 12*C F.l*F.p*X^5)
      (2*derivative F.b*F.q + 4*derivative F.c*F.p + 8*derivative F.e - 4*derivative F.p*F.c - 6*derivative F.q*F.b - 8*derivative F.r*F.a) +
    (rowTerm 25 (derivative F.a*C F.s*X^6 + 8*derivative F.m*X^6 - 4*derivative F.u*C F.l + 5*derivative F.u*C F.s - 24*F.a*C F.s*X^5 + 24*F.m*X^5)
      (2*derivative F.a*F.q + 4*derivative F.b*F.p + 8*derivative F.d - 6*derivative F.p*F.b - 8*derivative F.q*F.a - 10*derivative F.r) +
    (rowTerm 19 (24*C F.l*X^5 - 30*C F.s*X^5)
      (4*derivative F.a*F.p + 8*derivative F.c - 8*derivative F.p*F.a - 10*derivative F.q) +
    (rowTerm 13 (0)
      (8*derivative F.b - 10*derivative F.p) +
    (rowTerm 7 (0)
      (8*derivative F.a) +
    (0) * sqY F.u) * sqY F.u) * sqY F.u) * sqY F.u) * sqY F.u) * sqY F.u) * sqY F.u) * sqY F.u

theorem read (h : expansion F G j = 0) : Rows F G j := by
  unfold expansion at h
  have hu := sqY_monic F.u
  obtain ⟨he0,ho0,h⟩ := separate hu h
  obtain ⟨he1,ho1,h⟩ := separate hu h
  obtain ⟨he2,ho2,h⟩ := separate hu h
  obtain ⟨he3,ho3,h⟩ := separate hu h
  obtain ⟨he4,ho4,h⟩ := separate hu h
  obtain ⟨he5,ho5,h⟩ := separate hu h
  obtain ⟨he6,ho6,h⟩ := separate hu h
  obtain ⟨he7,ho7,h⟩ := separate hu h
  exact ⟨ho7,ho6,he5,ho5,he4,ho4,he3,ho3,he2,ho2,he1,ho1,he0,ho0⟩

end J2.FourFive
