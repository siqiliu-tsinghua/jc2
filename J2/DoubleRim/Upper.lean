module

public import J2.DoubleRim.Flat

/-! # The two highest brackets in the coincident direction -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial

variable {K : Type*} [Field K] {P Q R S H T : Plane K}
    {a b c d e t l u v w z p q r J : K} {m n i j k : ℕ} {f g : K[X]}

theorem top_product (hp : Bound (axis 0) P m) (hq : Bound (axis 0) Q n) :
    coeffX (P*Q) (m+n) = coeffX P m*coeffX Q n := by
  rw [coeffX_mul,Finset.sum_eq_single_of_mem m (by simp),Nat.add_sub_cancel_left]
  intro l _ h
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [hq.coeffX_zero (by omega),mul_zero]
  rw [hp.coeffX_zero (by omega),zero_mul]

theorem edge (E F : ℤ) (hp : Bound (axis 0) P m) (hq : Bound (axis 0) Q n) :
    coeffX (localJac E F P Q) (m+n) =
      (E-(m:K[X]))*coeffX P m*derivative (coeffX Q n)-
      derivative (coeffX P m)*((F-(n:K[X]))*coeffX Q n) := by
  have bound (E : ℤ) (P : Plane K) (m : ℕ) (hp : Bound (axis 0) P m) :
      Bound (axis 0) (radial E P) m ∧ Bound (axis 0) (MvPolynomial.pderiv 1 P) m := by
    constructor
    · apply bound_of_coeffX; intro i hi; rw [coeffX_radial,hp.coeffX_zero hi,mul_zero]
    apply bound_of_coeffX; intro i hi; rw [coeffX_dy,hp.coeffX_zero hi,map_zero]
  obtain ⟨h₁,h₂⟩ := bound E P m hp
  obtain ⟨h₃,h₄⟩ := bound F Q n hq
  rw [localJac,coeffX_sub,top_product h₁ h₄,top_product h₂ h₃,coeffX_radial,coeffX_dy,
    coeffX_dy,coeffX_radial]

theorem flat_top (hp : Rim m P 0) : ∃ a, coeffX P m = C a := by
  have hd : (coeffX P m).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeffX_coeff]
    by_contra hn
    have hh := hp.same rfl _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at hh
    omega
  exact ⟨_,eq_C_of_natDegree_eq_zero hd⟩

theorem remove (m n : ℕ) (P Q : Plane K) (a c : K) :
    localJac m n (P+MvPolynomial.C a*x K^m) (Q+MvPolynomial.C c*x K^n) = localJac m n P Q := by
  have hh (i : ℕ) (R : Plane K) (a : K) :
      radial i (R+MvPolynomial.C a*x K^i) = radial i R := by
    rw [radial,radial,map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,MvPolynomial.pderiv_pow]
    obtain _|i := i
    · simp
    simp [x]
    ring
  rw [localJac,localJac,hh,hh]
  simp [x]

variable [CharZero K] [IsAlgClosed K]

theorem flat_source (hb : b ≠ 0) (hl : l ≠ 0) (hj : J ≠ 0)
    (hp : P = vertical (X*(X-C b))*H)
    (hq : Q = vertical (X*(X-C b))*T+x K^35*vertical (C a*X+C l))
    (hh : Rim 23 H 0) (ht : Rim 35 T 0)
    (hs : localJac 24 36 P Q = MvPolynomial.C J*x K^57) :
    l+(a*b+l) = 0 := by
  obtain ⟨p,hp'⟩ := flat_top hh
  obtain ⟨q,hq'⟩ := flat_top ht
  have h₁ : Bound (axis 0) P (↑(23:ℕ)) := by
    apply bound_of_coeffX
    intro i hi
    rw [hp,coeffX_vertical_mul,hh.width.coeffX_zero hi,mul_zero]
  have h₂ : Bound (axis 0) Q (↑(35:ℕ)) := by
    apply bound_of_coeffX
    intro i hi
    rw [hq,coeffX_add,coeffX_vertical_mul,ht.width.coeffX_zero hi,mul_zero,
      coeffX_x_vertical,ite_eq_right (by omega),zero_add]
  have hv : coeffX Q 35 = X*(X-C b)*C q+(C a*X+C l) := by
    rw [hq,coeffX_add,coeffX_vertical_mul,hq',coeffX_x_vertical,ite_eq_left rfl]
  have hp'' : coeffX P 23 = 0 := by
    have h' := edge 24 36 h₁ h₂
    rw [hs,mul_comm,← vertical_C,coeffX_x_vertical,ite_eq_right (by decide),hv,
      hp,coeffX_vertical_mul,hp'] at h'
    have hm := congrArg (Polynomial.eval 0) h'
    norm_num [derivative_mul] at hm
    rw [hp,coeffX_vertical_mul,hp',show p = 0 by simpa [hb,hl] using hm,map_zero,mul_zero]
  have h₃ : Bound (axis 0) P (↑(22:ℕ)) := by
    apply bound_of_coeffX
    intro i hi
    by_cases he : i = 23
    · exact he ▸ hp''
    exact h₁.coeffX_zero (by omega)
  have he := edge 24 36 h₃ h₂
  rw [hs,mul_comm,← vertical_C,coeffX_x_vertical,ite_eq_left rfl,hv] at he
  have hh' := opposite (f := coeffX P 22) (g := X*(X-C b)*C q+(C a*X+C l))
    hj (by compute_degree!) (by norm_num at he ⊢;exact he.symm) hb
    (by rw [hp,coeffX_vertical_mul];simp) (by rw [hp,coeffX_vertical_mul];simp)
  simpa using hh'

/-- Equality of the two tangent sums is enough. The resulting
quadratic may split or have a repeated point in the opposite chart. -/
theorem endpoints (hb : b ≠ 0) (hl : l ≠ 0) (hl' : a*b+l ≠ 0) (hj : J ≠ 0)
    (hp : P = curve b u v*H+MvPolynomial.C e*x K^24)
    (hq : Q = curve b u v*T+x K^35*affine a l c)
    (hh : Rim 23 H (u+v)) (ht : Rim 35 T (u+v))
    (hs : localJac 24 36 P Q = MvPolynomial.C J*x K^57) :
    l+(a*b+l) = 0 := by
  by_contra hn
  obtain ⟨rfl,rfl⟩ := (meets hj hp hq hs).flat hb hl hl' hn
  rw [zero_add] at hh ht
  have he : curve b 0 0 = vertical (X*(X-C b)) := by simp [curve]
  have eq : Q = (vertical (X*(X-C b))*T+x K^35*vertical (C a*X+C l))+
      MvPolynomial.C c*x K^36 := by
    rw [hq,he,affine]
    simp only [map_add,map_mul,vertical_C,vertical_X]
    ring
  change localJac (↑(24:ℕ)) (↑(36:ℕ)) P Q = _ at hs
  rw [hp,he,eq,remove 24 36] at hs
  exact hn (flat_source hb hl hj rfl rfl hh ht hs)

end J2.DoubleRim
