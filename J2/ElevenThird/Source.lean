module

public import J2.ElevenThird.Primitive

/-! # Removing derivatives of unknown rows from the third centered constraint -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


def double (p N : K[X]) := 7*N*GD.radial p - 2*GD.radial N*p
def correction (A H : K[X]) := 7*theta 2 1 A H
def offset (f : K[X]) := GD.radial f - 3*f
def lift (N f : K[X]) := 7*N*offset f - GD.radial N*f

theorem double_eq (hv : 7*X*V = X*derivative U+2*U) (p : K[X]) :
    double p (X^2*U) = 7*X^3*move U V 2 p := by
  simp only [double,GD.radial,move,derivative_mul,derivative_pow,derivative_X]
  norm_num [map_ofNat]
  linear_combination 2*X^2*p*hv

theorem correction_eq
    (hs : X*(2*S-(U*derivative p-2*V*p)) = 2*X*derivative A*W-A*(X*derivative W+2*W))
    (r : K) :
    correction A (X^2*W+C r*A^2) = 7*X^3*(2*S-move U V 2 p) := by
  simp only [correction,theta_eq,move,map_add,derivative_mul,derivative_pow,derivative_C,
    derivative_X]
  norm_num [map_ofNat]
  linear_combination -7*X^2*hs

theorem offset_eq (f : K[X]) : offset (7*X^3*f) = 7*X^4*derivative f := by
  simp only [offset,GD.radial,derivative_mul,derivative_ofNat,derivative_pow,derivative_X]
  norm_num [map_ofNat]
  ring

theorem lift_eq (hv : 7*X*V = X*derivative U+2*U) (f : K[X]) :
    lift (X^2*U) (7*X^3*f) = 49*X^6*move U V 1 f := by
  rw [lift,offset_eq,GD.radial,move,derivative_mul,derivative_pow,derivative_X]
  norm_num [map_ofNat]
  linear_combination 7*X^5*f*hv

def lower (A p N H : K[X]) (c d : K) :=
  double p N + correction A H + 7*X^3*
    (2*C c*derivative p+2*C d*derivative A+C c^2*derivative (derivative A))

def upper (A p N H : K[X]) (c d : K) :=
  lift N (double p N+3*correction A H) +
    21*C c*X^2*offset (double p N + correction A H) +
    49*X^6*(6*C d*derivative p+3*C c^2*derivative (derivative p)+
      6*C c*C d*derivative (derivative A)+C c^3*derivative (derivative (derivative A)))

def delta (A p : K[X]) (c : K) := p+C c*derivative A

def target (A p N H : K[X]) (c d : K) :=
  9*A^2*upper A p N H c d - 63*X^3*A*delta A p c*lower A p N H c d +
    196*X^6*delta A p c^3

def column (A I : K[X]) := X^3*A^2*theta 5 3 A I

def Condition (A p N H : K[X]) (c d : K) :=
  ∃ I, X^2 ∣ I ∧ (5*target A p N H c d + 441*column A I).natDegree ≤ 30

def shear₂ (A p S F : K[X]) (c d : K) :=
  2*F = 2*S+2*C c*derivative p+2*C d*derivative A+C c^2*derivative (derivative A)

def shear₃ (A p S R G : K[X]) (c d : K) :=
  6*G = 6*R+6*C c*derivative S+6*C d*derivative p+3*C c^2*derivative (derivative p)+
    6*C c*C d*derivative (derivative A)+C c^3*derivative (derivative (derivative A))

theorem lower_eq (hv : 7*X*V = X*derivative U+2*U)
    (hs : X*(2*S-(U*derivative p-2*V*p)) = 2*X*derivative A*W-A*(X*derivative W+2*W))
    (he : shear₂ A p S F c d) (r : K) :
    lower A p (X^2*U) (X^2*W+C r*A^2) c d = 7*X^3*(2*F) := by
  rw [lower,double_eq hv,correction_eq hs,show 2*F = _ from he]
  ring

theorem upper_eq (hv : 7*X*V = X*derivative U+2*U)
    (hs : X*(2*S-(U*derivative p-2*V*p)) = 2*X*derivative A*W-A*(X*derivative W+2*W))
    (he : shear₃ A p S R G c d) (r : K) :
    upper A p (X^2*U) (X^2*W+C r*A^2) c d =
      49*X^6*(6*G-residual U V 1 p S R) := by
  rw [upper,double_eq hv,correction_eq hs,
    show 7*X^3*move U V 2 p + 3*(7*X^3*(2*S-move U V 2 p)) =
      7*X^3*(6*S-2*move U V 2 p) by ring,
    show 7*X^3*move U V 2 p + 7*X^3*(2*S-move U V 2 p) = 7*X^3*(2*S) by ring,
    lift_eq hv,offset_eq,residual,show 6*G = _ from he]
  simp only [move,map_sub,derivative_mul,derivative_ofNat]
  ring

theorem condition_of_width (hv : 7*X*V = X*derivative U+2*U)
    (hs : X*(2*S-(U*derivative p-2*V*p)) = 2*X*derivative A*W-A*(X*derivative W+2*W))
    (he : shear₂ A p S F c d) (hg : shear₃ A p S R G c d)
    (hi : X^2 ∣ I) (ht : theta 5 3 A I = 5*(X^3*residual U V 1 p S R))
    (hw : (27*A^2*G-9*A*delta A p c*F+2*delta A p c^3).natDegree ≤ 24) (r : K) :
    Condition A p (X^2*U) (X^2*W+C r*A^2) c d := by
  refine ⟨I,hi,?_⟩
  rw [target,column,ht,lower_eq hv hs he,upper_eq hv hs hg,
    show 5*(9*A^2*(49*X^6*(6*G-residual U V 1 p S R)) -
      63*X^3*A*delta A p c*(7*X^3*(2*F)) + 196*X^6*delta A p c^3) +
      441*(X^3*A^2*(5*(X^3*residual U V 1 p S R))) =
      C (490:K)*(X^6*(27*A^2*G-9*A*delta A p c*F+2*delta A p c^3)) by rw [map_ofNat]; ring]
  exact scalar_le _ (prod_le (natDegree_X_pow (R := K) 6).le hw)

end J2.ElevenThird
