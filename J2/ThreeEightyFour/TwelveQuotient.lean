module

public import J2.ThreeEightyFour.TwelveAffine

/-! # Normalizing both factors and bounding the quotient by two -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {T D F R : K[X]} {h c s t : K}

structure Normal (h : K) (D R F : K[X]) (s t : K) : Prop where
  dd : D.natDegree = 6
  dr : R.natDegree = 14
  df : F.natDegree = 8
  ld : D.coeff 6 = s
  lr : R.coeff 14 = s*t
  lf : F.coeff 8 = t
  second : D ∣ ode (special h) D
  first : ∃ c : K, equation (special h) R = C c
  prod : R = D*F

omit [CharZero K] [IsAlgClosed K] in
theorem set_lead (hd : D.natDegree = n) (hn : D ≠ 0) (hs : s ≠ 0) :
    ∃ a : K, (C a*D).natDegree = n ∧ (C a*D).coeff n = s := by
  have hl := leadingCoeff_ne_zero.mpr hn
  refine ⟨s/D.leadingCoeff,by rw [natDegree_C_mul (div_ne_zero hs hl),hd],?_⟩
  rw [coeff_C_mul,← hd,coeff_natDegree,div_mul_cancel₀ _ hl]

omit [CharZero K] [IsAlgClosed K] in
theorem Factors.normal (g : Factors (special h) D R) (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ D R F : K[X], Normal h D R F s t := by
  obtain ⟨F,hr⟩ := g.factor
  have hrn : R ≠ 0 := by have := g.dr; rintro rfl; simp at this
  have hdn := left_ne_zero_of_mul (hr ▸ hrn : D*F ≠ 0)
  have hfn := right_ne_zero_of_mul (hr ▸ hrn : D*F ≠ 0)
  have hf := g.dr
  rw [hr,natDegree_mul hdn hfn,g.dd] at hf
  obtain ⟨a,da,la⟩ := set_lead g.dd hdn hs
  obtain ⟨b,db,lb⟩ := set_lead (show F.natDegree = 8 by omega) hfn ht
  refine ⟨C a*D,C a*D*(C b*F),C b*F,da,?_,db,la,?_,lb,?_,?_,rfl⟩
  · rw [natDegree_mul (fun he => by simp [he] at da) (fun he => by simp [he] at db),da,db]
  · rw [show 14 = 6+8 from rfl,coeff_mul_add_eq_of_natDegree_le da.le db.le,la,lb]
  · obtain ⟨Z,hz⟩ := g.second
    refine ⟨Z,?_⟩
    rw [mul_assoc,← hz]
    simp [ode,derivative_mul]
    ring
  · obtain ⟨k,hk,_⟩ := g.first
    refine ⟨a*b*k,?_⟩
    rw [map_mul,← hk,hr]
    simp [equation,derivative_mul]
    ring

omit [CharZero K] [IsAlgClosed K] in
theorem special_eq (h : K) :
    special h = X^4+C (2*h)*X^2+C (40*(1-h))*X+C (h^2+40*(1-h)) := by
  simp [special,depressed,map_ofNat]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem small_quotient (hd : D.natDegree = 6) (ht : T.natDegree ≤ 4)
    (he : D ∣ ode T D) : ∃ u x y : K, ode T D = (C u*X^2+C x*X+C y)*D := by
  obtain ⟨W,hw⟩ := he
  have hm : W.natDegree ≤ 2 := by
    by_cases hz : W = 0
    · simp [hz]
    have h₁ := natDegree_derivative_le D
    have h₂ := natDegree_derivative_le (derivative D)
    have h₃ := natDegree_derivative_le T
    have hu : (ode T D).natDegree ≤ 8 := by
      unfold ode
      rw [mul_assoc,mul_assoc]
      apply natDegree_add_le _ _ |>.trans
      apply max_le
      · have := natDegree_mul_le (p := T) (q := derivative (derivative D))
        exact natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
      · have := natDegree_mul_le (p := derivative T) (q := derivative D)
        exact natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
    rw [hw,natDegree_mul (by rintro rfl; simp at hd) hz,hd] at hu
    omega
  refine ⟨W.coeff 2,W.coeff 1,W.coeff 0,?_⟩
  rw [hw,mul_comm]
  congr 1
  conv_lhs => rw [W.as_sum_range_C_mul_X_pow' (show W.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]
  ring

end J2.ThreeEightyFour.Twelve
