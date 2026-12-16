module

public import J2.SevenNine.Model

/-! # Reading weighted products and derivatives as polynomials on the highest line -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

variable {l t : ℤ} {w h : Polynomial K}
local notation "ω" => dir 2 1

def line (l : ℤ) (P : Plane K) := row (face ω l P)

structure Lead (P : Plane K) (l : ℤ) (f : Polynomial K) : Prop where
  bound : Bound ω P l
  read : line l P = f

theorem line_coeff (P : Plane K) (he : 2*(i:ℤ)+j = l) :
    (line l P).coeff i = entry P i j := by
  have ht : wt ω (idx i j) = l := by rw [wt_idx,dir_one,dir_zero]; omega
  have hh := profile_coeff (homogeneous_face ω l P) (by decide : (0:Fin 2) ≠ 1)
    (by decide) ht
  rw [idx_left,profile_zero,coeff_face,ite_eq_left ht] at hh
  exact hh

theorem line_low (P : Plane K) (hi : l < 2*(i:ℤ)) : (line l P).coeff i = 0 := by
  by_contra hn
  obtain ⟨d,hd,he⟩ := profile_hit (i := 0) hn
  have hh := (mem_face_iff.mp hd).2
  rw [wt_dir,he] at hh
  omega

theorem line_degree (P : Plane K) (hi : l ≤ 2*(i:ℤ)+1) : (line l P).natDegree ≤ i :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj => line_low P (by omega)

theorem lead_x (K : Type*) [Field K] : Lead (x K) 2 Polynomial.X :=
  ⟨bound_x _ _,(congrArg row (MvPolynomial.isWeightedHomogeneous_X K ω 0).weightedHomogeneousComponent_same).trans row_x⟩

theorem lead_y (K : Type*) [Field K] : Lead (y K) 1 1 :=
  ⟨bound_y _ _,(congrArg row (MvPolynomial.isWeightedHomogeneous_X K ω 1).weightedHomogeneousComponent_same).trans row_y⟩

theorem along_bound2 (hu : u.natDegree ≤ n) : Bound ω (along u) (2*n) := by
  intro d hd
  have hl := along_bound u d hd
  have hh := along_degree hu 1 d hd
  rw [wt_axis] at hl
  rw [wt_dir] at hh ⊢
  omega

namespace Lead
variable (hp : Lead P l f)
include hp

theorem add (hq : Lead Q l g) : Lead (P+Q) l (f+g) :=
  ⟨hp.bound.add hq.bound,by simp only [line,map_add,← hp.read,← hq.read]⟩

theorem sub (hq : Lead Q l g) : Lead (P-Q) l (f-g) :=
  ⟨hp.bound.sub hq.bound,by simp only [line,map_sub,← hp.read,← hq.read]⟩

theorem mul (hq : Lead Q t g) : Lead (P*Q) (l+t) (f*g) :=
  ⟨hp.bound.mul hq.bound,by rw [← hp.read,← hq.read,line,line,line,hp.bound.face_mul hq.bound,map_mul]⟩

theorem pow (n : ℕ) : Lead (P^n) (n*l) (f^n) :=
  ⟨hp.bound.pow n,by rw [← hp.read,line,line,hp.bound.face_pow,map_pow]⟩

theorem scale (c : K) : Lead (MvPolynomial.C c*P) l (Polynomial.C c*f) :=
  ⟨hp.bound.C_mul c,by rw [← hp.read,line,line,face_C_mul,map_mul,row_C]⟩

theorem dx : Lead (MvPolynomial.pderiv 0 P) (l-2) (Polynomial.derivative f) := by
  refine ⟨hp.bound.partial 0,?_⟩
  rw [← hp.read,line,line,show l-2 = l-ω 0 from rfl,face_partial,row_deriv_x]

theorem dy : Lead (MvPolynomial.pderiv 1 P) (l-1)
    ((l:K[X])*f-2*Polynomial.X*Polynomial.derivative f) := by
  refine ⟨hp.bound.partial 1,?_⟩
  have he := congrArg row (euler (homogeneous_face ω l P))
  rw [← hp.read,line,line,show l-1 = l-ω 1 from rfl,face_partial]
  simp only [map_add,map_mul,map_intCast,dir_zero,dir_one,row_y,row_x,row_deriv_x,
    Int.cast_ofNat,map_ofNat,Int.cast_one,one_mul] at he
  linear_combination he

theorem jac (hq : Lead Q t g) : Lead (J2.jac P Q) (l+t-3)
    ((t:K[X])*Polynomial.derivative f*g-(l:K[X])*f*Polynomial.derivative g) := by
  have h₁ := hp.dx.mul hq.dy
  have h₂ := hp.dy.mul hq.dx
  rw [show l-2+(t-1) = l+t-3 by omega] at h₁
  rw [show l-1+(t-2) = l+t-3 by omega] at h₂
  convert h₁.sub h₂ using 1 <;> first | rfl | ring

theorem eq (hq : Lead Q l g) (he : P = Q) : f = g := by rw [← hp.read,← hq.read,he]

end Lead

theorem Lead.low (h : Bound ω P l) (hl : l < t) : Lead P t 0 :=
  ⟨h.mono hl.le,by rw [line,h.face_zero hl,map_zero]⟩

theorem Lead.two (h : Lead P l f) : Lead (2*P) l (2*f) := by
  simpa only [map_ofNat] using h.scale 2

theorem Lead.three (h : Lead P l f) : Lead (3*P) l (3*f) := by
  simpa only [map_ofNat] using h.scale 3

theorem Lead.neg (h : Lead P l f) : Lead (-P) l (-f) := by
  simpa only [map_neg,map_one,neg_mul,one_mul] using h.scale (-1)

theorem Lead.lower (h : Lead P l 0) : Bound ω P (l-1) := by
  apply h.bound.drop
  by_contra hn
  exact profile_ne (homogeneous_face _ _ _) (by decide : (0:Fin 2) ≠ 1)
    (by decide) hn h.read

theorem lead_arg (hd : u.natDegree ≤ 5) : Lead (arg u) 13 (X^6) := by
  simpa only [mul_one,sub_zero,arg,show (↑(6:ℕ):ℤ)*2+1 = 13 by decide] using (((lead_x K).pow 6).mul (lead_y K)).sub
    (Lead.low (along_bound2 hd) (by decide))

theorem lead_G (hd : G.natDegree ≤ 3) : Lead (along G) 6 (C (G.coeff 3)*X^3) := by
  refine ⟨along_bound2 hd,?_⟩
  ext i
  rw [coeff_C_mul_X_pow]
  by_cases hi : i ≤ 3
  · rw [line_coeff (j := 6-2*i) _ (by omega),← slice_coeff,slice_along]
    split
    · rw [ite_eq_left (by omega),show i = 3 by omega]
    rw [Polynomial.coeff_zero,ite_eq_right (by omega)]
  rw [line_low _ (by omega),ite_eq_right (by omega)]

theorem Lead.op (h : Lead P l f) (hd : u.natDegree ≤ 5) :
    Lead (SevenNine.op u P) (l+10) (X^5*(13*X*derivative f-6*(l:K[X])*f)) := by
  have h₁ := ((lead_x K).pow 6).mul h.dx
  have h₂ := (lead_arg hd).dx.mul h.dy
  rw [show (6:ℕ)*(2:ℤ)+(l-2) = l+10 by omega] at h₁
  rw [show 13-2+(l-1) = l+10 by omega] at h₂
  convert h₁.sub h₂ using 1
  · rfl
  norm_num [derivative_X_pow,map_ofNat,map_natCast]
  ring

end J2.SevenNine
