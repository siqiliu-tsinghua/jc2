module

public import J2.TwinQuint.Resolve

/-! # Quadratic motions and a polynomial discriminant inequality -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Residue IntegralAxis IntegralTwo

variable {K : Type*} [Field K] [CharZero K] {P Q H₀ : Plane K}
    {A B F G H I N U V T W R S L M : K[X]} {a b c d e u s v w j h z J : K} {i n m : ℕ}

local notation "D" => derivative

def response (A U R : K[X]) := 4*A*U-2*br 2 5 A R

def width (A T W : K[X]) := 2*A*(W+5*T^2*D (D A))-5*(T*D A)^2

def constraint (A T W V S : K[X]) : Prop :=
  4*(-3*T*D W-5*T^3*D (D (D A))) = 60*A*V-30*br 2 4 A S

structure Frame (A B R S : K[X]) (s u w g j : K) : Prop where
  degA : A.natDegree = 10
  degB : B.natDegree = 25
  jn : j ≠ 0
  wn : w ≠ 0
  angle : br 2 5 A B = C j
  degR : R.natDegree = 2
  degS : S.natDegree ≤ 2
  bound : (width A (affine s u) (response A (affine (3*w) g) R)).natDegree ≤ 10
  third : constraint A (affine s u) (response A (affine (3*w) g) R)
    (affine (-4*s*w) (stage s u w g)) S

variable {g : K}

omit [CharZero K] in
private theorem low {n : ℕ} (hn : 1 ≤ n) (ha : A.natDegree ≤ n) (ht : T.natDegree ≤ 1) :
    (T*D A).natDegree ≤ n := natDegree_mul_le.trans ((add_le_add ht
      (natDegree_derivative_le A)).trans (by omega))

theorem Moved.height (h : Moved A B H I N j s u w d) :
    (twice (affine s u) A H).natDegree ≤ 10 := by
  have h₁ := low (by decide : 1 ≤ 10) h.degA.le (affine_deg s u)
  have h₂ : H.natDegree ≤ 10 := by
    by_cases he : H = 0
    · simp [he]
    have ht := (natDegree_add_le _ _).trans (max_le (h.width.trans (by decide : 10 ≤ 20))
      (show ((affine s u*D A)^2).natDegree ≤ 20 by rw [natDegree_pow];omega))
    have hn : A ≠ 0 := ne_zero_of_natDegree_gt (h.degA.symm ▸ (by decide : 0 < 10))
    rw [sub_add_cancel,natDegree_mul (mul_ne_zero (by norm_num) hn) he,← map_ofNat C,
      natDegree_C_mul (by norm_num : (4:K) ≠ 0),h.degA] at ht
    omega
  rw [twice,← map_ofNat C]
  refine (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h₂)
    (natDegree_mul_le.trans ?_))
  have ht := affine_deg s u
  have hd := (natDegree_derivative_le (D A)).trans (Nat.sub_le_sub_right (natDegree_derivative_le A) 1)
  rw [natDegree_pow]
  have := h.degA
  omega

omit [CharZero K] in
private theorem height3 (ha : A.natDegree = 10) (ht : T.natDegree ≤ 1)
    (hm : M.natDegree ≤ 10) : (six T A M).natDegree ≤ 10 := by
  rw [six,natDegree_neg,mul_assoc,← map_ofNat C]
  refine (natDegree_add_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (low (by decide) hm ht)) (natDegree_mul_le.trans ?_))
  have h₁ := natDegree_derivative_le A
  have h₂ := natDegree_derivative_le (D A)
  have h₃ := natDegree_derivative_le (D (D A))
  rw [natDegree_pow]
  omega

private theorem order (ha : A.natDegree = 10) (hm : M.natDegree ≤ 10)
    (hw : w ≠ 0) (hr : R.natDegree ≤ 2)
    (he : 5*M = response A (affine (3*w) g) R+C d) : R.natDegree = 2 := by
  by_contra hn
  have hd : (br 2 5 A R).natDegree ≤ 10 := by
    simp only [br,Nat.cast_ofNat,mul_assoc]
    have h₁ := natDegree_mul_le (p := A) (q := D R)
    have h₂ := natDegree_mul_le (p := D A) (q := R)
    have h₃ := natDegree_derivative_le R
    have h₄ := natDegree_derivative_le A
    rw [← map_ofNat C,← map_ofNat C]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans (by omega))
      ((natDegree_C_mul_le ..).trans (by omega)))
  have h₁ : (4*A*affine (3*w) g).natDegree ≤ 10 := by
    rw [show 4*A*affine (3*w) g = 5*M-C d+2*br 2 5 A R by rw [he,response];ring,
      ← map_ofNat C,← map_ofNat C]
    exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans hm) (by simp))) ((natDegree_C_mul_le ..).trans hd))
  have hv : (affine (3*w) g).natDegree = 1 := by
    unfold affine
    have ht : (C (3*w)*X).natDegree = 1 := by
      rw [natDegree_C_mul (mul_ne_zero (by norm_num) hw),natDegree_X]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [ht,natDegree_C];decide),ht]
  have hu := ne_zero_of_natDegree_gt (show 0 < (affine (3*w) g).natDegree by omega)
  have hy := ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega)
  rw [natDegree_mul (mul_ne_zero (by norm_num) hy) hu,← map_ofNat C,
    natDegree_C_mul (by norm_num : (4:K) ≠ 0),ha,hv] at h₁
  omega

theorem Moved.frame (h : Moved A B H I N j s u w d) :
    ∃ (R S : K[X]) (g : K), Frame A B R S s u w g j := by
  have hr := h.equations
  unfold raw at hr
  have ha := hr.angle
  obtain ⟨g,hg,hv⟩ := sources s u w d
  have h₂ := second_row hr
  have h₃ := third_row hr
  rw [hg] at h₂
  rw [hv] at h₃
  obtain ⟨R,a,hR,h₁⟩ := resolve2 h.degA h.degB h.jn ha h.height (affine_deg ..) h₂
  obtain ⟨S,hS,h₄⟩ := resolve3 h.degA h.jn ha (height3 h.degA (affine_deg ..) h.height)
    (affine_deg ..) h₃
  change 5*twice _ _ _ = response _ _ _+C a at h₁
  refine ⟨R,S,g,h.degA,h.degB,h.jn,h.wn,ha,order h.degA h.height h.wn hR h₁,hS,?_,?_⟩
  · have he : TwinQuint.width A (affine s u) (response A (affine (3*w) g) R) =
        5*(4*A*H-(affine s u*D A)^2)-C (2*a)*A := by
      rw [TwinQuint.width,map_mul,map_ofNat,← sub_eq_iff_eq_add.mpr h₁,twice]
      ring
    rw [he,← map_ofNat C]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.width)
      ((natDegree_C_mul_le ..).trans h.degA.le))
  have ht := congrArg D h₁
  rw [map_add,derivative_C,add_zero,derivative_mul,derivative_ofNat,zero_mul,zero_add] at ht
  rw [constraint,← ht]
  rw [six] at h₄
  linear_combination 5*h₄

end J2.TwinQuint
