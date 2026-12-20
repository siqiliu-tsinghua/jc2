module

public import J2.ThreeNinetyOne.Eleven.Tail

/-! # Six more coefficients from the third central moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue GD

variable {K : Type*} [Field K] [CharZero K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]} {h d l r w : K[X]}

theorem System.odd_root (e : System f g a b p q t s β z J)
    (hh : h.eval 0 ≠ 0) (hf : Agree 18 f (h^4)) (ha : Agree 18 a (4*h^3*d)) :
    Agree 18 (h*(t-4*h*d^3)) (2*d*(p-6*h^2*d^2)) := by
  have ho : Agree 18 (8*f^2*t-4*f*a*p+a^3)
      (8*(h^4)^2*t-4*h^4*(4*h^3*d)*p+(4*h^3*d)^3) :=
    ((((Agree.refl _).mul (hf.pow 2)).mul (.refl _)).sub
      ((((Agree.refl _).mul hf).mul ha).mul (.refl _))).add (ha.pow 3)
  have hp := ho.symm.dvd e.odd
  apply (xpow_cancel (f:=8*h^7) (g:=h*(t-4*h*d^3)-2*d*(p-6*h^2*d^2))
    (by norm_num [hh])).mp
  convert hp using 1
  ring

omit [CharZero K] in
theorem any_corrected (hf : Agree n f (h^4)) (ha : Agree n a (4*h^3*d))
    (hd : d = drift 6 1 u v h) (p t : K[X]) (z : K) :
    Agree n (corrected₂ f a p u v z)
      (-4*h^3*drive₂ h d u v z + 2*(p-6*h^2*d^2)) ∧
    Agree n (corrected₃ f a p t u v z)
      (4*h^3*drive₃ h d u v z + 3*(t-4*h*d^3)-3*drift 24 2 u v (p-6*h^2*d^2)) := by
  rw [← drive_two h d u v z hd,← drive_three h d u v z hd]
  have hl := hf.radial.sub ((Agree.refl 20).mul hf)
  constructor
  · have hm : Agree n (corrected₂ f a p u v z) (corrected₂ (h^4) (4*h^3*d) p u v z) :=
      ((Agree.refl _).sub (drift_congr ha 24 3 u v)).add
        ((Agree.refl _).mul ((Agree.refl _).mul hl))
    convert hm using 1
    unfold corrected₂ two
    ring
  have hm : Agree n (corrected₃ f a p t u v z) (corrected₃ (h^4) (4*h^3*d) p t u v z) :=
    (((Agree.refl _).sub (drift_congr
      ((Agree.refl _).sub (drift_congr ha 24 3 u v)) 24 2 u v)).sub
        ((Agree.refl _).mul ((Agree.refl _).mul hf))).sub
        ((Agree.refl _).mul ((Agree.refl _).mul hl))
  convert hm using 1
  simp only [corrected₃,three,drift,GD.radial,map_sub,derivative_mul,
    derivative_ofNat,zero_mul,zero_add]
  ring

omit [CharZero K] in
theorem drift_strip (hd : d = drift 6 1 u v h) (w : K[X]) :
    18*d*(-4*h^3*w)-9*h*drift 24 2 u v (-4*h^3*w) =
      36*h^3*drift 12 0 u v (h*w) := by
  rw [hd]
  norm_num [drift,GD.radial,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem odd_strip (hh : h.eval 0 ≠ 0) (hd : d = drift 6 1 u v h)
    (ho : Agree n (h*t) (2*d*p)) (hw : Agree n (-4*h^3*w) (14*C J*p))
    (hl : Agree n (-4*h^3*l) (18*C J*(t-drift 24 2 u v p))) :
    Agree n (7*h*l) (-9*drift 12 0 u v (h*w)) := by
  have hc := ((Agree.refl (18*d)).mul hw).sub
    ((Agree.refl (9*h)).mul (drift_congr hw 24 2 u v))
  rw [drift_strip hd] at hc
  have hs : drift 24 2 u v (14*C J*p) = 14*C J*drift 24 2 u v p := by
    simp only [drift,GD.radial,derivative_mul,derivative_C,derivative_ofNat]
    ring
  rw [hs] at hc
  have hz := (Agree.refl (126*C J)).mul ho
  have hx : Agree n (7*h*(-4*h^3*l)) (36*h^3*drift 12 0 u v (h*w)) := by
    refine ((Agree.refl (7*h)).mul hl).trans (Agree.trans ?_ hc.symm)
    convert hz.sub (Agree.refl (126*C J*h*drift 24 2 u v p)) using 1 <;> ring
  apply (xpow_cancel (f:=-4*h^3) (by norm_num [hh])).mp
  unfold Agree at hx
  convert hx using 1
  ring

end J2.ThreeNinetyOne.Eleven
