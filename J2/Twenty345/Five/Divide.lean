module

public import J2.Twenty345.Five.Sparse

/-! # Exact remainders of the two sparse polynomials -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {R : Type*} [CommRing R] [CharP R 5]

theorem division7 (x a b : R) :
    (7*x^6+a*(x-1)+(a*x+b))*
      (x^5*(x-1)^4) -
    (2*x^8+2*x^7+2*x^6+2*x^5+2*x^4+(a-b)*x^2+(a+b)*x+a+b)*
      (x^7+(a*x+b)*(x-1)) =
    (a*b+b^2)*x^0+
    (a^2+a*b)*x^1+
    (-2*b^2)*x^2+
    (2*a*b+b^2)*x^3+
    (-a^2+a*b+2*b)*x^4+
    (a+b)*x^5+
    (a+b)*x^6 := by
  grind only

theorem division8 (x a b c : R) :
    (8*x^7-7*x^6+5*c*x^4+a*(x-1)^2+(a*x+b)*(2*(x-1)))*
      (x^5*(x-1)^3) -
    (-2*x^7+2*x^6+2*x^5+(2*c-2)*x^4-2*c*x^2+(-2*c^2+a-b)*x-2*c^2+2*a)*
      (x^8-x^7+c*x^5+(a*x+b)*(x-1)^2) =
    (2*c^2*b-2*a*b)*x^0+
    (2*c^2*a-2*c^2*b-2*a^2-2*a*b+b^2)*x^1+
    (-2*c^2*a-2*c^2*b+2*c*b-2*a^2+a*b-2*b^2)*x^2+
    (-2*c^2*a+2*c^2*b+2*c*a+c*b+2*a*b+b^2)*x^3+
    (2*c^2*a+c*a-a^2+a*b+2*b)*x^4+
    (2*c^3-2*c*a-c*b+a+b)*x^5+
    (2*c^3-2*c*a-c*b+a+b)*x^6+
    (-2*c*a-2*a+b)*x^7 := by
  grind only

end J2.Twenty345.Five
