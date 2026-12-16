module

public import J2.DoubleRim.Residue
public import J2.Quintic.Shift

/-! # The Jacobian on the monic quadratic through two tangent positions -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial
open MvPolynomial (pderiv)

variable {K : Type*} [Field K] {P Q R S H T : Plane K}
    {a b c d e t l u v w z p q r J : K} {m n i j k : ℕ} {f g : K[X]}

/-- The two roots start at 0 and b with tangent coefficients u and v. -/
def curve (b u v : K) :=
  y K*(y K-MvPolynomial.C b)-x K*(MvPolynomial.C u*(y K-MvPolynomial.C b)+MvPolynomial.C v*y K)

def affine (a l c : K) :=
  MvPolynomial.C a*y K+MvPolynomial.C l+MvPolynomial.C c*x K

theorem curve_eq (b u v : K) :
    curve b u v = Residue.quadWeight (u+v)-MvPolynomial.C b*y K+MvPolynomial.C (b*u)*x K := by
  rw [curve,Residue.quadWeight,map_add,map_mul]
  ring

theorem curve_shape (b u v : K) : MonicY (curve b u v) 2 ∧ Rim 1 (curve b u v) (u+v) := by
  have hd := Rim.quadratic (u+v)
  have ht := (Rim.linear (u+v)).2
  have h₁ : Rim 1 (MvPolynomial.C b*y K) (u+v) := by
    refine ⟨ht.width.C_mul b,?_,fun h => (ht.same h).C_mul b⟩
    rw [tilt,map_mul,subst_C]
    exact ht.other.C_mul _
  have h₂ : Rim 1 (MvPolynomial.C (b*u)*x K) (u+v) := by
    have h := Rim.horizontal (show (C (b*u)*X).natDegree ≤ 1 by compute_degree!) (u+v)
    rw [map_mul,along_C,along_X] at h
    exact h
  rw [curve_eq]
  refine ⟨?_,(hd.2.sub h₁).add h₂⟩
  have hy : Bound (axis 1) (MvPolynomial.C b*y K) 1 := (bound_y _ _).C_mul _
  have hx : Bound (axis 1) (MvPolynomial.C (b*u)*x K) 0 := (bound_x _ _).C_mul _
  refine ⟨(hd.1.bound.sub (hy.mono (by decide))).add (hx.mono (by decide)),?_⟩
  rw [slice_add,slice_sub,hd.1.top,hy.slice_zero (by decide),hx.slice_zero (by decide),
    sub_zero,add_zero]

def Meets (b u v p q : K) : Prop :=
  ∀ w z : K, z*(z-b) = w*(u*(z-b)+v*z) →
    (p+q)*z-b*p-w*(u*q+v*p) = 0 → w = 0

def point (w z : K) := MvPolynomial.eval ![w,z]

@[simp] theorem point_x (w z : K) : point w z (x K) = w := by
  simp [point,x]

@[simp] theorem point_y (w z : K) : point w z (y K) = z := by
  simp [point,y]

@[simp] theorem point_c (w z a : K) : point w z (MvPolynomial.C a) = a := by
  simp [point]

/-- The Jacobian on the quadratic makes the intersection with a
specific line lie over zero. No irreducibility of the quadratic is used. -/
theorem meets (hj : J ≠ 0)
    (hp : P = curve b u v*H+MvPolynomial.C e*x K^24)
    (hq : Q = curve b u v*T+x K^35*affine a l c)
    (hs : localJac 24 36 P Q = MvPolynomial.C J*x K^57) :
    Meets b u v l (a*b+l) := by
  intro w z hw h₁
  have h₀ : point w z (curve b u v) = 0 := by
    simp only [curve,map_sub,map_add,map_mul,point_x,point_y,point_c,hw,sub_self]
  have h₂ : point w z (pderiv 0 (curve b u v)) = -(u*(z-b)+v*z) := by
    simp [curve,x,y,point]
  have h₃ : point w z (pderiv 1 (curve b u v)) = 2*z-b-w*(u+v) := by
    simp [curve,x,y,point]
    ring
  have h₄ : pderiv 1 (affine a l c) = MvPolynomial.C a := by simp [affine,x,y]
  have h₅ : pderiv 0 (affine a l c) = MvPolynomial.C c := by simp [affine,x,y]
  have h₆ : point w z (affine a l c) = a*z+l+c*w := by simp [affine]
  have hh := congrArg (point w z) hs
  rw [hp,hq,localJac,radial,radial] at hh
  simp only [map_add,map_mul,map_sub,map_pow,map_intCast,map_natCast,
    MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow,MvPolynomial.pderiv_C,h₀,h₂,h₃,h₄,h₅,
    point_x,point_c,show pderiv 0 (x K) = 1 by simp [x],
    show pderiv 1 (x K) = 0 by simp [x],map_one,map_zero,h₆] at hh
  norm_num at hh
  apply eq_zero_of_pow_eq_zero (n := 57)
  apply mul_left_cancel₀ hj
  linear_combination -hh-w^35*point w z H*h₁-2*a*w^35*point w z H*hw

theorem constant_quad [IsAlgClosed K] (hc : c ≠ 0)
    (h : ∀ w : K, a*w^2+b*w+c = 0 → w = 0) : a = 0 ∧ b = 0 := by
  let f := C a*X^2+C b*X+C c
  have hd : f.natDegree = 0 := by
    by_contra hn
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_root f (degree_ne_of_natDegree_ne hn)
    have he : a*w^2+b*w+c = 0 := by simpa [IsRoot,f] using hw
    exact hc (by simpa [h w he] using he)
  have h₁ := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 1 by omega)
  have h₂ := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 2 by omega)
  norm_num [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C] at h₁ h₂
  exact ⟨h₂,h₁⟩

/-- A non-opposite pair of nonzero leading values forces both
tangent coefficients to vanish, even if just one starts at zero. -/
theorem Meets.flat [CharZero K] [IsAlgClosed K]
    (h : Meets b u v p q) (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hn : p+q ≠ 0) : u = 0 ∧ v = 0 := by
  have ht (w : K) (hw : -((u*q+v*p)*(u*p+v*q))*w^2+2*b*p*q*(u-v)*w+ -(b^2*p*q) = 0) :
      w = 0 := by
    let z := (b*p+w*(u*q+v*p))/(p+q)
    have he : (p+q)*z = b*p+w*(u*q+v*p) := by unfold z;field_simp
    refine h w z ?_ (by rw [he];ring)
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination hw + ((p+q)*(z-b-w*(u+v))+(b*p+w*(u*q+v*p)))*he
  obtain ⟨h₁,h₂⟩ := constant_quad (by simp [hb,hp,hq]) ht
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by simp [hb,hp,hq]))
  subst v
  rw [← mul_add,← mul_add,add_comm q p] at h₁
  have hu : u = 0 := by by_contra hu; simp [hu,hn] at h₁
  exact ⟨hu,hu⟩

end J2.DoubleRim
