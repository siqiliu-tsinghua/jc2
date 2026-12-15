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

def e220 (c d h u v w R U l : K) :=
  -4*c^5*d+4*c^5*h-8*c^4*d*u+16*c^4*d+8*c^4*h*u-4*c^4*h-8*c^3*d^2+16*c^3*d*h-8*c^3*d*v-
  4*c^3*d*u^2+24*c^3*d*u-24*c^3*d-8*c^3*h^2+8*c^3*h*v+4*c^3*h*u^2-8*c^3*h*u-8*c^3*l-
  8*c^2*d^2*u+15*c^2*d^2+16*c^2*d*h*u-24*c^2*d*h-8*c^2*d*v*u+16*c^2*d*v+8*c^2*d*u^2-
  24*c^2*d*u-8*c^2*d*w+16*c^2*d-8*c^2*h^2*u+9*c^2*h^2+8*c^2*h*v*u-8*c^2*h*v-4*c^2*h*u^2+
  8*c^2*h*w-2*c^2*v*w-8*c^2*u*l+12*c^2*l+3*c^2*R-3*c^2*U+6*c*d^2*u-6*c*d^2-16*c*d*h*u+
  8*c*d*h-2*c*d*v^2+8*c*d*v*u-8*c*d*v-4*c*d*u^2-4*c*d*u*w+8*c*d*u+8*c*d*w-4*c*d+10*c*h^2*u+
  2*c*h*v^2-8*c*h*v*u+4*c*h*u*w-8*c*h*w+2*c*v*w+8*c*u*l-2*c*u*R+2*c*u*U-6*c*w^2-4*c*l-
  2*c*R+4*c*U+2*d^2*v*u-2*d^2*v-d^2*u^2+2*d^2*u+2*d^2*w-d^2-4*d*h*v*u-4*d*h*w+4*d*v*w+
  2*h^2*v*u+2*h^2*v+h^2*u^2+2*h^2*w-2*h*v^2-4*h*v*w-4*h*u*w+2*v*u*l-2*v*R+2*v*U-u^2*R+
  u^2*U+2*u*R+3*w^2+2*w*l-R

set_option maxHeartbeats 3600000 in
set_option linter.unusedSimpArgs false in
theorem e220_eq :
    rho 5 ((block c u v w)^2*quad c d h R U l)
      - 2*rho 3 ((block c u v w)^2*middle c d h)
      + 3*rho 1 ((block c u v w)^2) = e220 c d h u v w R U l := by
  rw [Functional.start,Functional.start,Functional.start]
  unfold e220
  simp only [block,cubic,middle,axisTerm,delta,quad,quad.panel₂,third,chord,
    show ∀ (u : K[X]), u^3 = u*(u*u) from fun x => by ring,sq,mul_assoc,
    Functional.inc,Functional.dec,Functional.scale,Functional.step,Functional.num,
    Functional.lower,Functional.fin,one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  norm_num [mass,Nat.choose]
  ring

end Extra

end J2.DoubleSeven
