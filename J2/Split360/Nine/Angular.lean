module

public import J2.Split360.Nine.Shift
public import J2.TwoTen.Ten.Local
public import J2.Approx.DoubleTerm

/-! # The second angular deviation at a ramified quintuple center -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

def Test (A : K[X]) := 3*A.coeff 9*A.coeff 15 ≠ A.coeff 12^2

theorem Test.form [CharZero K] {B' : K[X]} (h : EndForm 3 5 5 3 A B' u J)
    (hu : u ≠ 0) (hj : J ≠ 0) : Test A := by
  obtain ⟨g,hg⟩ := TwoTen.Ten.Angle.read (h.normalize hu)
    (mul_ne_zero (mul_ne_zero hj (inv_ne_zero (pow_ne_zero _ hu))) (inv_ne_zero (pow_ne_zero _ hu)))
  intro he
  rw [h.leadA] at he
  apply g.test hg
  rw [coeff_mul_C,coeff_mul_C]
  have hx := mul_inv_cancel₀ (pow_ne_zero 3 hu)
  linear_combination (u^3)⁻¹^2*he - (3*A.coeff 9*(u^3)⁻¹)*hx

theorem Test.transfer (h : Test q) (hc : c ≠ 0) (he : p.comp (C t*X)=C c*q) :
    Test p := by
  have hi (i : ℕ) : p.coeff i*t^i=c*q.coeff i := by
    simpa only [comp_C_mul_X_coeff,coeff_C_mul] using congrArg (fun f : K[X] => f.coeff i) he
  intro hp
  apply h
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  rw [show c^2*(3*q.coeff 9*q.coeff 15)=3*(c*q.coeff 9)*(c*q.coeff 15) by ring,
    ← mul_pow,← hi 9,← hi 15,← hi 12]
  linear_combination t^24*hp

structure Angle (P : Plane K) (b : K) : Prop where
  nz : b ≠ 0
  monic : MonicY P 30
  front : border P=((X-C b)*(X+C b))^15
  plus : Bound (inward 1 3) (center b P) (-(15:ℤ))
  minus : Bound (inward 1 3) (center (-b) P) (-(15:ℤ))
  test : Test (initialCol (center b P) 1 3 15)

theorem Aligned.terminal (h : Aligned P U t 66)
    (hu : Bound (inward 1 3) (center a U) (-(15:ℤ))) :
    Bound (inward 1 3) (center (t*a) P) (-(15:ℤ)) ∧
    (Test (initialCol (center a U) 1 3 15) → Test (initialCol (center (t*a) P) 1 3 15)) := by
  obtain ⟨B,W,r,s,g⟩ := h.recenter a
  obtain ⟨Q,hq,hc⟩ := g.zoomed (n:=3) (by decide) (m:=15) (by decide) (zoom_eq hu)
  have hp := zoom_inward (by decide : 0<3) (m:=15) ⟨_,hq⟩
  refine ⟨hp,?_⟩
  rw [zoom_eq hp] at hq
  have hx := mul_left_cancel₀ (pow_ne_zero 15 (MvPolynomial.X_ne_zero 0)) hq
  subst Q
  obtain ⟨c,hn,he⟩ := hc.front (by decide)
  exact fun ht => ht.transfer hn he

end J2.Split360.Nine
