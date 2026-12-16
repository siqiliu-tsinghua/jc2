module

public import J2.IntegralAxis.Degree

/-! # Five rows of the quadratic and cubic fold at the twentyfold root -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V : Plane K} {A B H D E F G R T W Z L : K[X]}
    {a b c d e j u v z w : K} {i k l m n : ℕ}
local notation "∂" => Polynomial.derivative

/-- Jacobian in the variable of degree two and then the coefficient variable. -/
structure Rows (A B H D E F G : K[X]) (j b a d e : K) : Prop where
  quartic : 2*A*∂ D-3*∂ A*D = C j*X
  cubic : 2*A*∂ E+B*∂ D-2*∂ A*E-3*∂ B*D = C b
  square : 2*A*∂ F+B*∂ E-∂ A*F-2*∂ B*E-3*∂ H*D = C a
  linear : 2*A*∂ G+B*∂ F-∂ B*F-2*∂ H*E = C d
  constant : B*∂ G-∂ H*F = C e

structure Sizes (A B H D E F : K[X]) : Prop where
  da : A.natDegree = 14
  db : B.natDegree ≤ 13
  dh : H.natDegree ≤ 13
  dd : D.natDegree = 21
  de : E.natDegree ≤ 20
  df : F.natDegree ≤ 20

theorem rows (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 3)
    (hs : jac P Q = x K^4*vertical (C j*X)+x K^3*vertical (C b)+
      x K^2*vertical (C a)+x K*vertical (C d)+vertical (C e)) :
    Rows (coeffX P 2) (coeffX P 1) (coeffX P 0) (coeffX Q 3) (coeffX Q 2)
      (coeffX Q 1) (coeffX Q 0) j b a d e := by
  have hp' (i : ℕ) (h : 2 < i) : coeffX P i = 0 := hp.coeffX_zero (by omega)
  have hq' (i : ℕ) (h : 3 < i) : coeffX Q i = 0 := hq.coeffX_zero (by omega)
  rw [show x K*vertical (C d) = x K^1*vertical (C d) by rw [pow_one],
    show vertical (C e) = x K^0*vertical (C e) by rw [pow_zero,one_mul]] at hs
  have h₄ := congrArg (fun p => coeffX p 4) hs
  have h₃ := congrArg (fun p => coeffX p 3) hs
  have h₂ := congrArg (fun p => coeffX p 2) hs
  have h₁ := congrArg (fun p => coeffX p 1) hs
  have h₀ := congrArg (fun p => coeffX p 0) hs
  simp only [coeffX_add,coeffX_x_vertical] at h₄ h₃ h₂ h₁ h₀
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_dx] at h₄ h₃ h₂ h₁ h₀
  norm_num [hp',hq',-coeffX_zero] at h₄ h₃ h₂ h₁ h₀
  constructor
  · linear_combination h₄
  · linear_combination h₃
  · linear_combination h₂
  · linear_combination h₁
  linear_combination h₀

variable [CharZero K]

theorem Sizes.lower (s : Sizes A B H D E F) (h : Rows A B H D E F G j b a d e) :
    H.natDegree ≤ 12 := by
  obtain ⟨da,db,dh,dd,de,df⟩ := s
  have ha : A ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  have dl := natDegree_derivative B
  have dm := natDegree_derivative H
  have dn := natDegree_derivative E
  have dp := natDegree_derivative F
  have dq := natDegree_derivative A
  have dg : (∂ G).natDegree ≤ 18 := by
    by_contra! hl
    have hi := h.linear
    have hg : ∂ G ≠ 0 := ne_zero_of_natDegree_gt hl
    have he : 2*(A*∂ G) = C d-B*∂ F+∂ B*F+2*∂ H*E := by linear_combination hi
    have hd : (2*(A*∂ G)).natDegree ≤ 32 := by rw [he]; compute_degree!; omega
    rw [← map_ofNat C,natDegree_C_mul (by norm_num),natDegree_mul ha hg] at hd
    omega
  have := natDegree_derivative G
  by_contra! hx
  have hn : ∂ H ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (∂ H).natDegree)
  have df' : F.natDegree ≤ 19 := by
    by_contra! hy
    have he : ∂ H*F = B*∂ G-C e := by linear_combination -h.constant
    have hd : (∂ H*F).natDegree ≤ 31 := by rw [he]; compute_degree!; omega
    rw [natDegree_mul hn (ne_zero_of_natDegree_gt hy)] at hd
    omega
  have he : 3*(∂ H*D) = 2*A*∂ F+B*∂ E-∂ A*F-2*∂ B*E-C a := by
    linear_combination -h.square
  have hd : (3*(∂ H*D)).natDegree ≤ 32 := by rw [he]; compute_degree!; omega
  rw [← map_ofNat C,natDegree_C_mul (by norm_num),
    natDegree_mul hn (ne_zero_of_natDegree_gt (by omega : 0 < D.natDegree))] at hd
  omega

end J2.TwentyFold
