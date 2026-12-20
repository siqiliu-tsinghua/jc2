module

public import J2.ThreeNinetyOne.Eleven.Root

/-! # Second and third displacements of the fourth root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue GD

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]} {h d l r w : K[X]}

def drive₂ (h d : K[X]) (u v z : K) :=
  drift 6 0 u v d-C (2*z)*(X^2*(GD.radial h-5*h))

def drive₃ (h d : K[X]) (u v z : K) :=
  drift 6 0 u v (drift 6 0 u v d)-(5*C u+4*C v*X)*drift 6 0 u v d-
  C (12*u*z)*(X^2*h)-C (24*v*z)*(X^3*(GD.radial h-5*h))

theorem entered (h d : K[X]) (u v : K) (hd : d = drift 6 1 u v h) :
    drift 24 3 u v (4*h^3*d) = 12*h^2*d^2+4*h^3*drift 6 0 u v d := by
  norm_num [drift,GD.radial,derivative_mul,derivative_pow,map_ofNat] at hd ⊢
  linear_combination -12*h^2*d*hd

theorem drive_two (h d : K[X]) (u v z : K) (hd : d = drift 6 1 u v h) :
    corrected₂ (h^4) (4*h^3*d) (6*h^2*d^2) u v z = -4*h^3*drive₂ h d u v z := by
  rw [corrected₂,two,entered h d u v hd]
  norm_num [drive₂,GD.radial,derivative_pow,map_ofNat]
  ring

theorem crossed (h d w : K[X]) (u v : K) (hd : d = drift 6 1 u v h)
    (hw : w = drift 6 0 u v d) :
    drift 24 2 u v (6*h^2*d^2-4*h^3*w) =
    12*h*d^3-4*h^3*(drift 6 0 u v w-(5*C u+4*C v*X)*w) := by
  norm_num [drift,GD.radial,derivative_mul,derivative_pow,map_ofNat] at hd hw ⊢
  linear_combination (-12*h*d^2+12*h^2*w)*hd-12*h^2*d*hw

theorem drive_three (h d : K[X]) (u v z : K) (hd : d = drift 6 1 u v h) :
    corrected₃ (h^4) (4*h^3*d) (6*h^2*d^2) (4*h*d^3) u v z = 4*h^3*drive₃ h d u v z := by
  rw [corrected₃,three,entered h d u v hd,show 3*(6*h^2*d^2)-
    (12*h^2*d^2+4*h^3*drift 6 0 u v d) = 6*h^2*d^2-4*h^3*drift 6 0 u v d by ring,
    crossed h d _ u v hd rfl]
  norm_num [drive₃,GD.radial,derivative_pow,map_ofNat]
  ring

theorem corrected_congr (hf : Agree n f (h^4)) (ha : Agree n a (4*h^3*d))
    (hp : Agree n p (6*h^2*d^2)) (ht : Agree n t (4*h*d^3))
    (hd : d = drift 6 1 u v h) (z : K) :
    Agree n (corrected₂ f a p u v z) (-4*h^3*drive₂ h d u v z) ∧
    Agree n (corrected₃ f a p t u v z) (4*h^3*drive₃ h d u v z) := by
  rw [← drive_two h d u v z hd,← drive_three h d u v z hd]
  have hl := hf.radial.sub ((Agree.refl 20).mul hf)
  constructor
  · exact (((Agree.refl _).mul hp).sub (drift_congr ha 24 3 u v)).add
      ((Agree.refl _).mul ((Agree.refl _).mul hl))
  exact ((((Agree.refl _).mul ht).sub (drift_congr
    (((Agree.refl _).mul hp).sub (drift_congr ha 24 3 u v)) 24 2 u v)).sub
    ((Agree.refl _).mul ((Agree.refl _).mul hf))).sub
    ((Agree.refl _).mul ((Agree.refl _).mul hl))

theorem System.driven [CharZero K] (e : System f g a b p q t s β z J)
    (hf : Agree 49 f (h^4)) (ha : a = drift 24 4 u v f)
    (hd : d = drift 6 1 u v h) :
    Agree 12 (corrected₂ f a p u v z) (-4*h^3*drive₂ h d u v z) ∧
    Agree 12 (corrected₃ f a p t u v z) (4*h^3*drive₃ h d u v z) := by
  have hi := hf.lower (by decide : 12 ≤ 49)
  have hj : Agree 12 a (4*h^3*d) := by
    rw [ha,hd,← drift_power]
    exact drift_congr hi _ _ _ _
  obtain ⟨hp,ht⟩ := e.power hi hj
  exact corrected_congr hi hj hp ht hd z

end J2.ThreeNinetyOne.Eleven
