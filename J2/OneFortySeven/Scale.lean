module

public import J2.OneFortySeven.Mother
public import J2.Local.Rim

/-! # Independent changes of scale in the chart -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {J d t : K}
  {E F : ℤ} {i m r : ℕ}

theorem localJac_dilate (h : localJac E F P Q = C J*x K^i) (t u a b : K) :
    localJac E F (dilate t u a P) (dilate t u b Q) = C (a*b*u*J*t^i)*x K^i := by
  have hh : localJac E F (dilate t u a P) (dilate t u b Q) =
      C (a*b*u)*subst (C t*x K) (C u*y K) (localJac E F P Q) := by
    rw [dilate,dilate,localJac_scale]
    simp [localJac,radial,pderiv_subst,x,y]
    ring
  rw [hh,h,map_mul (subst _ _),map_pow (subst _ _),subst_x,subst_C,mul_pow]
  simp only [map_mul,map_pow]
  ring

theorem border_dilate (t u a : K) (P : Plane K) :
    border (dilate t u a P) = Polynomial.C a * (border P).comp (Polynomial.C u*Polynomial.X) := by
  rw [dilate,map_mul,border_C]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,Polynomial.add_comp]
  | mul_X p j ih =>
    rw [map_mul,map_mul,map_mul,ih,Polynomial.mul_comp]
    fin_cases j
    · change _ * border (subst _ _ (x K)) = _ * (border (x K)).comp _
      simp
    · change _ * border (subst _ _ (y K)) = _ * (border (y K)).comp _
      simp

theorem Rim.scale (h : Rim m P d) (ht : t ≠ 0) :
    Rim m (dilate t 1 1 P) (t*d) := by
  refine ⟨h.width.dilate _ _ _,?_,fun e =>
    (h.same ((mul_eq_zero.mp e).resolve_left ht)).dilate _ _ _⟩
  have hh : tilt (t*d) (dilate t 1 1 P) = dilate t 1 1 (tilt d P) := by
    simp [tilt,dilate,subst_subst,shiftY,mul_left_comm,mul_assoc]
  rw [hh]
  exact h.other.dilate _ _ _

namespace OneFortySeven

theorem Frame.scale (h : Frame r P Q f J) (ht : t ≠ 0) :
    ∃ J', Frame r (dilate t 1 1 P) (dilate t 1 1 Q) f J' :=
  ⟨_,h.which,h.fst.dilate _ _ _,h.snd.dilate _ _ _,by simp [border_dilate,h.first],
    by simp [border_dilate,h.second],h.degree,h.root,h.light,
    mul_ne_zero (by simpa using h.jn : 1*1*1*J ≠ 0) (pow_ne_zero _ ht),
    localJac_dilate h.eqn _ _ _ _⟩

open Polynomial in
theorem border_mother {u a w : K} {A B : Polynomial K}
    (hu : u ≠ 0) (ha : a ≠ 0)
    (hp : border P = Polynomial.C u*(A.comp (Polynomial.X+Polynomial.C w))^r)
    (he : A.comp (Polynomial.C w*Polynomial.X+Polynomial.C w) = Polynomial.C a * B) :
    border (dilate 1 w (u*a^r)⁻¹ P) = B^r := by
  rw [border_dilate,hp,mul_comp,C_comp,pow_comp,comp_assoc,add_comp,X_comp,C_comp,he,
    mul_pow,← map_pow,← mul_assoc (Polynomial.C u),← map_mul,← mul_assoc,
    ← map_mul,inv_mul_cancel₀ (mul_ne_zero hu (pow_ne_zero _ ha)),map_one,one_mul]

end OneFortySeven
end J2
