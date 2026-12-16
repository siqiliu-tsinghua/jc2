module

public import J2.AxisEight.Orders

/-! # The straightened table and its leading coefficients -/

@[expose] public section
noncomputable section
namespace J2.AxisEight
open Polynomial Residue IntegralAxis

variable {K : Type*} [Field K] {P Q U V W Z T : Plane K} {J j k z a u v w c e : K}
    {A B F G H I M N D E R L p q f g h b d r s t : K[X]} {i l m n : ℕ}

/-- The information from infinity needed in the finite root calculation. -/
structure Straight (P Q : Plane K) (J : K) : Prop where
  jne : J ≠ 0
  source : jac P Q = MvPolynomial.C J*x K^6
  wp : Bound (axis 0) P 3
  wq : Bound (axis 0) Q 4
  da : (coeffX P 3).natDegree = 24
  dp : (border P).natDegree = 27
  dq : (border Q).natDegree = 36
  db : (coeffX P 1).natDegree = 26
  de : (coeffX P 2).natDegree = 25
  lc : (coeffX P 2).leadingCoeff * (derivative (border P)).leadingCoeff =
    9*(coeffX P 1).leadingCoeff^2

theorem quartic_border (hs : Shape 4 8 Q) (hl : L.natDegree = 1) :
    (border (shift L Q)).natDegree = 36 := by
  have h := congrArg (fun T => border (shift L T)) hs.bound.expand_x
  simp only [shift,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_mul,
    map_pow,subst_x,subst_vertical,map_sub,border_x,border_vertical,zero_sub] at h
  have h₀ : (coeffX Q 0).natDegree < 32 := hs.low _ (by decide)
  have h₁ : (coeffX Q 1).natDegree < 32 := hs.low _ (by decide)
  have h₂ : (coeffX Q 2).natDegree < 32 := hs.low _ (by decide)
  have h₃ : (coeffX Q 3).natDegree < 32 := hs.low _ (by decide)
  have h₄ : (coeffX Q 4).natDegree = 32 := hs.degree
  have ht : ((-L)^4*coeffX Q 4).natDegree = 36 := by
    rw [natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr (ne_zero_of_natDegree_gt
      (show 0 < L.natDegree by omega)))) (ne_zero_of_natDegree_gt (show 0 < (coeffX Q 4).natDegree by omega)),
      natDegree_pow,natDegree_neg,hl,h₄]
  rw [coeffX_zero] at h₀
  unfold shift
  rw [h,natDegree_add_eq_right_of_natDegree_lt _,ht]
  rw [ht]
  compute_degree!
  omega

variable [CharZero K]

theorem straight (h : Model 1 8 P Q R J) : ∃ U V : Plane K, ∃ j, Straight U V j := by
  obtain ⟨L,j,hl,hj,he⟩ := straighten h
  obtain ⟨hf,hh,hm⟩ := x_shift h.first.bound L
  have ha : (coeffX P 3).natDegree = 24 := h.first.degree
  have hu : (coeffX P 2).natDegree < 24 := h.first.low _ (by decide)
  have hv : (coeffX P 1).natDegree < 24 := h.first.low _ (by decide)
  have hw : (coeffX P 0).natDegree < 24 := h.first.low _ (by decide)
  have hn := ne_zero_of_natDegree_gt (show 0 < L.natDegree by omega)
  have ha' := ne_zero_of_natDegree_gt (show 0 < (coeffX P 3).natDegree by omega)
  have ht : (coeffX P 0-L*coeffX P 1+L^2*coeffX P 2).natDegree <
      (L^3*coeffX P 3).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hn) ha',natDegree_pow,hl,ha]
    rw [coeffX_zero] at hw
    compute_degree!
    omega
  have ht' : (coeffX P 1-2*L*coeffX P 2).natDegree < (C 3*(L^2*coeffX P 3)).natDegree := by
    rw [natDegree_C_mul (by norm_num),natDegree_mul (pow_ne_zero _ hn) ha',natDegree_pow,hl,ha]
    compute_degree!
    omega
  have ht'' : (coeffX P 2).natDegree < (C 3*(L*coeffX P 3)).natDegree := by
    rw [natDegree_C_mul (by norm_num),natDegree_mul hn ha',hl,ha]
    omega
  rw [show (3:K[X]) = C 3 by rw [map_ofNat],mul_assoc (C 3)] at hf hh
  have hp : (border (shift L P)).natDegree = 27 := by
    rw [← coeffX_zero,hm,natDegree_sub_eq_right_of_natDegree_lt ht,
      natDegree_mul (pow_ne_zero _ hn) ha',natDegree_pow,hl,ha]
  refine ⟨_,_,_,hj,he,width h.first.bound L,width h.second.bound L,
    by rw [top h.first.bound];exact h.first.degree,hp,quartic_border h.second hl,?_,?_,?_⟩
  · rw [hh,natDegree_add_eq_right_of_natDegree_lt ht',natDegree_C_mul (by norm_num),
      natDegree_mul (pow_ne_zero _ hn) ha',natDegree_pow,hl,ha]
  · rw [hf,natDegree_sub_eq_right_of_natDegree_lt ht'',natDegree_C_mul (by norm_num),
      natDegree_mul hn ha',hl,ha]
  · rw [hf,hh,leadingCoeff_derivative,hp,← coeffX_zero,hm,
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree ht),
      leadingCoeff_add_of_degree_lt (degree_lt_degree ht'),
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree ht'')]
    simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow]
    norm_num
    ring

end J2.AxisEight
