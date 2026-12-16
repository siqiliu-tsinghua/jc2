module

public import J2.Fourteen23.Difference

/-! # A constant horizontal displacement is detected by the first moment -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem amp (ha : 0 < A.natDegree) (B : K[X]) : ∃ u, Amplitude A B u := by
  have hn := ne_zero_of_natDegree_gt ha
  have hL := leadingCoeff_ne_zero.mpr hn
  have hd : (B % A).natDegree < A.natDegree := by
    by_cases h : B % A = 0
    · rwa [h,natDegree_zero]
    exact (natDegree_lt_natDegree h (degree_mod_lt _ hn))
  exact ⟨_,B % A,hd,(div_mul_cancel₀ _ hL).symm,⟨B / A,by
    linear_combination -(EuclideanDomain.mod_add_div B A)⟩⟩

omit [IsAlgClosed K] in
theorem constant_change (hL : 4*A*derivative B-6*derivative A*B = C J)
    (hn : J ≠ 0) (h : 3*D*derivative B-6*derivative D*B+
      4*A*derivative E-5*derivative A*E = 0)
    (hc : 6*B*D-4*A*E = C a) :
    ∃ v : K, D = C v*derivative A ∧ E = C v*derivative B := by
  have hu := congrArg derivative hc
  simp only [derivative_sub,derivative_mul,derivative_ofNat,derivative_C] at hu
  have he : D*derivative B-derivative A*E = 0 := by
    apply mul_left_cancel₀ (by norm_num : (9:K[X]) ≠ 0)
    linear_combination hu+h
  refine ⟨-a/J,?_⟩
  have hs : C J*C (-a/J) = -C a := by rw [← map_mul,mul_div_cancel₀ _ hn,map_neg]
  constructor <;> apply mul_left_cancel₀ (C_ne_zero.mpr hn) <;> rw [← mul_assoc,hs]
  · linear_combination -derivative A*hc-D*hL+4*A*he
  linear_combination -derivative B*hc-E*hL+6*B*he

omit [CharZero K] [IsAlgClosed K] in
theorem first_zero (ha : 2 ≤ A.natDegree)
    (hu : Amplitude A B a) (hn : a ≠ 0) (hp : D = C v*derivative A)
    (hq : E = C v*derivative B)
    (hm : Amplitude (A^2) (A*(X*E)-D*(X*B)) 0) : D = 0 ∧ E = 0 := by
  have hv := ((Amplitude.deriv ha (X*B)).scale v).sub (hu.extend.scale v)
  have h : v*0-v*a = 0 := by
    apply Amplitude.unique _ hm
    rw [derivative_mul,derivative_X] at hv
    rw [hp,hq]
    convert hv using 1
    ring
  have hv' : v = 0 := (mul_eq_zero.mp (by simpa using h : v*a = 0)).resolve_right hn
  simp [hp,hq,hv']

omit [CharZero K] [IsAlgClosed K] in
theorem first_constant (hw : (6*B*D-4*A*E).natDegree ≤ 1)
    (hd : D.coeff 1 = 0) (he : E.coeff 0 = 0)
    (ha : A.coeff 0 = 0) (hb : B.coeff 1 = 0) :
    ∃ t, 6*B*D-4*A*E = C t := by
  let W := 6*B*D-4*A*E
  refine ⟨W.coeff 0,eq_C_of_natDegree_eq_zero ?_⟩
  apply Nat.eq_zero_of_le_zero
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show i = 1 ∨ 1 < i by omega) with rfl|hi
  · rw [coeff_sub,mul_assoc,mul_assoc,← map_ofNat (C : K →+* K[X]) 6,← map_ofNat (C : K →+* K[X]) 4,
      coeff_C_mul,coeff_C_mul,mul_coeff_one,mul_coeff_one,hd,he,ha,hb]
    ring
  exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt hi)

end J2.Fourteen23
