module

public import J2.OuterFour.Rows

/-! # Degree reduction and descent of both primitive equations to the square variable -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L D M f u v : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

def One (f u N : K[X]) : Prop :=
  f*derivative N-3*derivative f*N = f*u

def Two (f u v M : K[X]) : Prop :=
  f*(M+2*X*derivative M)-7*X*derivative f*M = f*(4*v-5*X*u^2)

omit [IsAlgClosed K] in
theorem small_one (hf : F.natDegree = 14) (hb : B.natDegree ≤ 15)
    (hh : F*derivative N-3*derivative F*N = F*B) :
    ∃ M, F*derivative M-3*derivative F*M = F*B ∧ M.natDegree ≤ 16 := by
  have ht : (theta 3 1 F N).natDegree ≤ F.natDegree+16 := by
    rw [show theta 3 1 F N = -(X*(F*B)) by rw [theta_eq]; norm_num; linear_combination -X*hh,
      natDegree_neg]
    have hl := natDegree_mul_le (p := F) (q := B)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  obtain ⟨c,hc⟩ := integral_part (by omega : 0 < F.natDegree) (by decide) ht
  refine ⟨_,?_,hc⟩
  rw [map_sub,derivative_C_mul,derivative_pow]
  norm_num [map_ofNat]
  linear_combination hh

omit [IsAlgClosed K] in
theorem small_two (hf : F.natDegree = 14) (hb : B.natDegree ≤ 15)
    (ha : A.natDegree ≤ 30) (hh : 2*F*derivative N-7*derivative F*N = F*(4*A-5*B^2)) :
    N.natDegree ≤ 49 := by
  by_contra! hn
  have ht : theta 7 2 F N = -(X*(F*(4*A-5*B^2))) := by
    rw [theta_eq]; norm_num; linear_combination -X*hh
  have hd := (theta_degree (m := 7) (n := 2) (ne_zero_of_natDegree_gt (by omega :
    0 < F.natDegree)) (ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)) (by omega)).2
  have hs : (4*A-5*B^2).natDegree ≤ 30 := by
    apply (natDegree_sub_le ..).trans
    rw [← map_ofNat C,← map_ofNat C]
    exact max_le ((natDegree_C_mul_le ..).trans ha)
      ((natDegree_C_mul_le ..).trans (by rw [natDegree_pow]; omega))
  have hq := natDegree_mul_le (p := F) (q := 4*A-5*B^2)
  have hv := natDegree_mul_le (p := X) (q := F*(4*A-5*B^2))
  rw [natDegree_X] at hv
  rw [ht,natDegree_neg] at hd
  omega

omit [IsAlgClosed K] in
theorem project_one (hd : N.natDegree ≤ 16)
    (h : expand K 2 f*derivative N-3*derivative (expand K 2 f)*N =
      expand K 2 f*(X*expand K 2 u)) :
    ∃ M, One f u M ∧ M.natDegree ≤ 8 := by
  have hh := congrArg (fun p : K[X] => p.comp (-X)) h
  simp only [sub_comp,mul_comp,deriv_neg,expand_even,X_comp,show (3:K[X]).comp (-X) = 3 by simp] at hh
  have he : (N+N.comp (-X)).comp (-X) = N+N.comp (-X) := by
    rw [add_comp,comp_assoc,neg_comp,X_comp,neg_neg,comp_X,add_comm]
  obtain ⟨M,hm⟩ := even_part he
  have hd' := natDegree_add_le N (N.comp (-X))
  rw [hm,natDegree_expand,natDegree_comp,natDegree_neg,natDegree_X] at hd'
  refine ⟨M,?_,by omega⟩
  have ht : expand K 2 f*derivative (expand K 2 M)-3*derivative (expand K 2 f)*expand K 2 M =
      2*expand K 2 f*(X*expand K 2 u) := by
    rw [← hm,map_add]
    linear_combination h - hh
  rw [deriv_even,deriv_even] at ht
  unfold One
  apply expand_injective (by decide : 0 < 2)
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num) X_ne_zero)
  simp only [map_sub,map_mul,map_ofNat]
  linear_combination ht

omit [IsAlgClosed K] in
theorem project_two (hd : N.natDegree ≤ 49)
    (h : 2*expand K 2 f*derivative N-7*derivative (expand K 2 f)*N =
      expand K 2 f*(4*expand K 2 v-5*(X*expand K 2 u)^2)) :
    ∃ M, Two f u v M ∧ M.natDegree ≤ 24 := by
  have hh := congrArg (fun p : K[X] => p.comp (-X)) h
  simp only [sub_comp,mul_comp,pow_comp,deriv_neg,expand_even,X_comp,neg_mul,neg_sq,
    show (2:K[X]).comp (-X) = 2 by simp,show (4:K[X]).comp (-X) = 4 by simp,
    show (5:K[X]).comp (-X) = 5 by simp,show (7:K[X]).comp (-X) = 7 by simp] at hh
  have he : (N-N.comp (-X)).comp (-X) = -(N-N.comp (-X)) := by
    rw [sub_comp,comp_assoc,neg_comp,X_comp,neg_neg,comp_X,neg_sub]
  obtain ⟨M,hm,hd'⟩ := odd_bound (n := 24) he (by
    apply (natDegree_sub_le ..).trans
    rw [natDegree_comp,natDegree_neg,natDegree_X]; omega)
  refine ⟨M,?_,hd'⟩
  have ht : 2*expand K 2 f*derivative (X*expand K 2 M)-7*derivative (expand K 2 f)*(X*expand K 2 M) =
      2*expand K 2 f*(4*expand K 2 v-5*(X*expand K 2 u)^2) := by
    rw [← hm,map_sub]
    linear_combination h + hh
  rw [derivative_mul,derivative_X,deriv_even,deriv_even] at ht
  unfold Two
  apply expand_injective (by decide : 0 < 2)
  apply mul_left_cancel₀ (show (2:K[X]) ≠ 0 by norm_num)
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,expand_X]
  linear_combination ht

theorem Rows.primitive (r : Rows P f u v) (hn : J ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9) :
    (∃ N, One f u N ∧ N.natDegree ≤ 8) ∧ (∃ M, Two f u v M ∧ M.natDegree ≤ 24) := by
  have hd : (expand K 2 f).natDegree = 14 := by rw [natDegree_expand,r.deg]
  have hf := ne_zero_of_natDegree_gt (show 0 < (expand K 2 f).natDegree by omega)
  have hu : (X*expand K 2 u).natDegree ≤ 15 :=
    natDegree_mul_le.trans (by rw [natDegree_X,natDegree_expand]; have := r.du; omega)
  have hv : (expand K 2 v).natDegree ≤ 30 := by rw [natDegree_expand]; have := r.dv; omega
  obtain ⟨W,hw⟩ := primitive_one hf r.first hn hj r.one
  obtain ⟨B,hb,hd'⟩ := small_one hd hu hw
  obtain ⟨V,hV⟩ := primitive_two hf r.first hn hj r.one r.two
  exact ⟨project_one hd' hb,project_two (small_two hd hu hv hV) hV⟩

end J2.OuterFour
