module

public import J2.LightEight.Model

/-! # The two intermediate moments and the ordinary low moment -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
open MomentAt

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem med₀ (w b e g x y : K) :
    rho 4 (axis w^2*(model w b e g x y)+
      rem32 w b (lineE w e g) (quad w b x g)) = 0 := by
  rw [MomentAt.start w]
  simp only [rem32,model,inner,lineE,quad,tau,defect,MomentAt.five,four,cube,sq,mul_assoc,
    inc,dec,scale,left,right,num,lower,stop,zero,fin,MomentAt.mixed,pureY,pureZ,nil,constant,y1,y0,z1,z0,
    one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  ring

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem med₁ (w b e g x y : K) :
    rho 4 (axis w^3*(model w b e g x y)+
      axis w*rem32 w b (lineE w e g) (quad w b x g)) = 0 := by
  rw [MomentAt.start w]
  simp only [rem32,model,inner,lineE,quad,tau,defect,MomentAt.five,four,cube,sq,mul_assoc,
    inc,dec,scale,left,right,num,lower,stop,zero,fin,MomentAt.mixed,pureY,pureZ,nil,constant,y1,y0,z1,z0,
    one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  ring

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem lo (w b e g x y : K) :
    rho 3 (axis w^3*(model w b e g x y)+
      rem43 w b (lineE w e g) (quad w b x g)) = 0 := by
  rw [MomentAt.start w]
  simp only [rem43,model,inner,lineE,quad,tau,defect,MomentAt.five,four,cube,sq,mul_assoc,
    inc,dec,scale,left,right,num,lower,stop,zero,fin,MomentAt.mixed,pureY,pureZ,nil,constant,y1,y0,z1,z0,
    one_mul,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceAdd]
  ring

end J2.LightEight
