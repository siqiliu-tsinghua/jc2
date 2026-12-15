module

public import J2.DoubleSeven.Functional

/-! # Evaluating the weighted moments for the cubic probe -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H : K[X]}
    {c d h u v w r s l t R S U V q : K}
open TwoTwentyEight

namespace Extra

def e212 (c d h u v w R U l : K) :=
  c^3*d-c^3*h+c^2*d*u-3*c^2*d-c^2*h*u+2*c*d^2-4*c*d*h+c*d*v-2*c*d*u+3*c*d+2*c*h^2-c*h*v+
  2*c*l+d^2*u-2*d^2-2*d*h*u+2*d*h-d*v+d*u+d*w-d+h^2*u-h*w+u*l-l-R+U

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem e212_eq :
    rho 5 (delta c^2*block c u v w*quad c d h R U l)
      - rho 3 (delta c^2*block c u v w*middle c d h)
      + rho 1 (delta c^2*block c u v w) = e212 c d h u v w R U l := by
  rw [Functional.start,Functional.start,Functional.start]
  unfold e212
  simp only [block,cubic,middle,axisTerm,delta,quad,quad.panel₂,third,chord,
    show ∀ (u : K[X]), u^3 = u*(u*u) from fun x => by ring,sq,mul_assoc,
    Functional.inc,Functional.dec,Functional.scale,Functional.step,Functional.num,
    Functional.lower,Functional.fin,one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  norm_num [mass,Nat.choose]
  ring

def e313 (c d h u v w R U l t : K) :=
  -c^4*d+c^4*h-c^3*d*u+4*c^3*d+c^3*h*u-3*c^2*d^2+6*c^2*d*h-c^2*d*v+3*c^2*d*u-6*c^2*d-
  3*c^2*h^2+c^2*h*v-3*c^2*l-2*c*d^2*u+6*c*d^2+4*c*d*h*u-6*c*d*h+2*c*d*v-3*c*d*u-c*d*w+
  4*c*d-2*c*h^2*u+c*h*w-2*c*u*l+3*c*l+3*c*R-3*c*U-d^3+3*d^2*h-d^2*v+2*d^2*u-3*d^2-3*d*h^2+
  2*d*h*v-2*d*h*u+2*d*h-d*v+d*u+d*w-3*d*l-d+h^3-h^2*v+3*h*l-v*l+u*l+u*R-u*U-l+t-2*R+U

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem e313_eq :
    rho 7 (delta c^3*block c u v w*third c d h R U l S V q t)
      - rho 5 (delta c^3*block c u v w*quad c d h R U l)
      + rho 3 (delta c^3*block c u v w*middle c d h)
      - rho 1 (delta c^3*block c u v w) = e313 c d h u v w R U l t := by
  rw [Functional.start,Functional.start,Functional.start,Functional.start]
  unfold e313
  simp only [block,cubic,middle,axisTerm,delta,quad,quad.panel₂,third,chord,
    show ∀ (u : K[X]), u^3 = u*(u*u) from fun x => by ring,sq,mul_assoc,
    Functional.inc,Functional.dec,Functional.scale,Functional.step,Functional.num,
    Functional.lower,Functional.fin,one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  norm_num [mass,Nat.choose]
  ring

end Extra

end J2.DoubleSeven
