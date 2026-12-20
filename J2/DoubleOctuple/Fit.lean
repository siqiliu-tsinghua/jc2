module

public import J2.DoubleOctuple.Moment

/-! # A bounded quadratic through both moving centres to precision five -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

structure Fit (A B D p u : K[X]) : Prop where
  middle : D.natDegree ≤ 2
  height : p.natDegree ≤ 4
  unit : p.eval 0 ≠ 0
  apart : u.eval 0 ≠ 0
  lift : X^131 ∣ u^2-p
  first : X^5 ∣ D+u-A
  second : X^5 ∣ D+(-u)-B

omit [CharZero K] [IsAlgClosed K] in
theorem cut5 (f : K[X]) : ∃ A, A.natDegree ≤ 4 ∧ X^5 ∣ f-A := by
  have he : (X:K[X])^5 ≠ 1 := fun hh => by
    have := congrArg natDegree hh
    rw [natDegree_X_pow,natDegree_one] at this
    omega
  have hd : (f %ₘ (X^5)).natDegree < 5 := by
    simpa using natDegree_modByMonic_lt f (monic_X_pow 5) he
  refine ⟨_,by exact Nat.le_of_lt_succ hd,f /ₘ X^5,?_⟩
  linear_combination -(modByMonic_add_div f (X^5))

omit [IsAlgClosed K] in
theorem lift (hA : A.eval 0 ≠ 0) (hp : X^5 ∣ A^2-f) (hn : 5 ≤ n) :
    ∃ u, u.eval 0 ≠ 0 ∧ X^5 ∣ u-A ∧ X^n ∣ u^2-f := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨A,hA,by simp,hp⟩
  | succ n hn ih =>
    obtain ⟨u,hu,he,g,hg⟩ := ih
    let a := -g.eval 0/(2*u.eval 0)
    have h : X ∣ g+2*u*C a+X^n*C a^2 := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      simp only [eval_add,eval_mul,eval_ofNat,eval_C,eval_pow,eval_X,zero_pow (by omega : n ≠ 0),
        zero_mul,add_zero,a]
      field_simp
      ring
    refine ⟨u+X^n*C a,by simpa [show n ≠ 0 by omega] using hu,?_,?_⟩
    · rw [add_sub_right_comm]
      exact dvd_add he (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _)
    · rw [show (u+X^n*C a)^2-f = X^n*(g+2*u*C a+X^n*C a^2) by linear_combination hg,pow_succ]
      exact mul_dvd_mul_left _ h

omit [IsAlgClosed K] in
theorem Scene.fit (h : Scene P Q f J z) (ha : Site P Q 0 A) (hb : Site P Q z B) :
    ∃ D p u, Fit A B D p u := by
  obtain ⟨M,hm,he⟩ := cut5 (A+B)
  have hm' : M.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases le_or_gt i 4 with hj|hj
    · have hh := X_pow_dvd_iff.mp he i (by omega)
      rw [coeff_sub,h.balance ha hb (by omega) hj,zero_sub,neg_eq_zero] at hh
      exact hh
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  let D := C (2:K)⁻¹*M
  have hd : D.natDegree ≤ 2 := (natDegree_C_mul_le ..).trans hm'
  have he' : X^5 ∣ A+B-2*D := by
    have h₂ : 2*D = M := by
      dsimp only [D]
      rw [← mul_assoc,← show C (2:K) = 2 by rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two],← map_mul,mul_inv_cancel₀ (by norm_num),map_one,one_mul]
    rwa [h₂]
  have hz : (A-D).eval 0 ≠ 0 := by
    have hh := X_pow_dvd_iff.mp he' 0 (by decide)
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_add,eval_mul,eval_ofNat,ha.root,hb.root] at hh
    rw [eval_sub,ha.root]
    intro hu
    exact h.apart (by linear_combination hh - 2*hu)
  obtain ⟨p,hp,ht⟩ := cut5 ((A-D)^2)
  obtain ⟨u,hu,h₁,h₂⟩ := lift hz ht (by decide : 5 ≤ 131)
  refine ⟨D,p,u,hd,hp,?_,hu,h₂,?_,?_⟩
  · have hh := X_pow_dvd_iff.mp ht 0 (by decide)
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_pow,sub_eq_zero] at hh
    exact hh ▸ pow_ne_zero 2 hz
  · rwa [show D+u-A = u-(A-D) by ring]
  · rw [show D+-u-B = -((A+B-2*D)+(u-(A-D))) by ring]
    exact dvd_neg.mpr (dvd_add he' h₁)

end J2.DoubleOctuple
