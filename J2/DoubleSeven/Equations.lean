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

def e110 (c d h u w : K) :=
  -c*d+c*h-d*u+d+h*u-w

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
theorem e110_eq :
    rho 3 (block c u v w*middle c d h)
      - rho 1 (block c u v w) = e110 c d h u w := by
  rw [Functional.start,Functional.start]
  unfold e110
  simp only [block,cubic,middle,axisTerm,delta,quad,quad.panel₂,third,chord,
    show ∀ (u : K[X]), u^3 = u*(u*u) from fun x => by ring,sq,mul_assoc,
    Functional.inc,Functional.dec,Functional.scale,Functional.step,Functional.num,
    Functional.lower,Functional.fin,one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  norm_num [mass,Nat.choose]
  ring

def e211 (c d h u v l : K) :=
  c^2*d-c^2*h+c*d*u-2*c*d-c*h*u+d^2-2*d*h+d*v-d*u+d+h^2-h*v+l

set_option maxHeartbeats 1600000 in
set_option linter.unusedSimpArgs false in
theorem e211_eq :
    rho 5 (delta c*block c u v w*quad c d h R U l)
      - rho 3 (delta c*block c u v w*middle c d h)
      + rho 1 (delta c*block c u v w) = e211 c d h u v l := by
  rw [Functional.start,Functional.start,Functional.start]
  unfold e211
  simp only [block,cubic,middle,axisTerm,delta,quad,quad.panel₂,third,chord,
    show ∀ (u : K[X]), u^3 = u*(u*u) from fun x => by ring,sq,mul_assoc,
    Functional.inc,Functional.dec,Functional.scale,Functional.step,Functional.num,
    Functional.lower,Functional.fin,one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  norm_num [mass,Nat.choose]
  ring

end Extra

end J2.DoubleSeven
