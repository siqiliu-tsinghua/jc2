module

public import J2.Fourteen392.Support

/-! # 两种位置方程的系数 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Good Orbit360

open scoped Classical

variable {K : Type*} [Field K] {F G : K[X]} {z : K}

theorem form_coeff (h : form F G = C z) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n+1), ((18:K)+3*i-2*↑(n-i:ℕ))*F.coeff i*G.coeff (n-i)) = 0 := by
  have hx (V : K[X]) (n : ℕ) : (X*derivative V).coeff n = n*V.coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,mul_comm]; simp
  have hc (V W : K[X]) : (V*W).coeff n =
      ∑ i ∈ Finset.range (n+1), V.coeff i*W.coeff (n-i) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => V.coeff i*W.coeff j)]
  have hh := congrArg (fun P : K[X] => P.coeff n) h
  change (form F G).coeff n = (C z).coeff n at hh
  rw [form,coeff_sub,coeff_add,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,
    coeff_C,ite_eq_right hn.ne',hc F G,hc _ G,hc F _] at hh
  rw [← hh]
  simp only [hx,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

structure RowsFive (f1 f2 f3 f4 f5 a b : K) : Prop where
  eq1 : 26*f1 + 31*a = 0
  eq2 : 23*f2 + 28*f1*a + 33*b = 0
  eq3 : 20*f3 + 25*f2*a + 30*f1*b = 0
  eq4 : 17*f4 + 22*f3*a + 27*f2*b = 0
  eq5 : 14*f5 + 19*f4*a + 24*f3*b = 0
  eq6 : 16*f5*a + 21*f4*b = 0

set_option maxHeartbeats 1300000 in
theorem Support.rowsFive (h : Support 5 2 F G) :
    RowsFive (F.coeff 4) (F.coeff 3) (F.coeff 2) (F.coeff 1) (F.coeff 0)
      (G.coeff 1) (G.coeff 0) := by
  have hd := h.df
  have he := h.dg
  have hf : F.coeff 5 = 1 := by rw [← hd,coeff_natDegree,h.left.leadingCoeff]
  have hg : G.coeff 2 = 1 := by rw [← he,coeff_natDegree,h.right.leadingCoeff]
  have hf' (n) (hn : 5 < n) : F.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' (n) (hn : 2 < n) : G.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨_,hc⟩ := h.base
  constructor
  · have ht := form_coeff hc 6 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 5 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 4 (by decide)
    norm_num [Finset.sum_range_succ,hg,hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 3 (by decide)
    norm_num [Finset.sum_range_succ,hg,hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 2 (by decide)
    norm_num [Finset.sum_range_succ,hg] at ht
    linear_combination ht
  · have ht := form_coeff hc 1 (by decide)
    norm_num [Finset.sum_range_succ] at ht
    linear_combination ht

structure RowsSeven (f1 f2 f3 f4 f5 f6 f7 a b c d e : K) : Prop where
  eq1 : 26*f1 + 31*a = 0
  eq2 : 23*f2 + 28*f1*a + 33*b = 0
  eq3 : 20*f3 + 25*f2*a + 30*f1*b + 35*c = 0
  eq4 : 17*f4 + 22*f3*a + 27*f2*b + 32*f1*c + 37*d = 0
  eq5 : 14*f5 + 19*f4*a + 24*f3*b + 29*f2*c + 34*f1*d + 39*e = 0
  eq6 : 11*f6 + 16*f5*a + 21*f4*b + 26*f3*c + 31*f2*d + 36*f1*e = 0
  eq7 : 8*f7 + 13*f6*a + 18*f5*b + 23*f4*c + 28*f3*d + 33*f2*e = 0
  eq8 : 10*f7*a + 15*f6*b + 20*f5*c + 25*f4*d + 30*f3*e = 0
  eq9 : 12*f7*b + 17*f6*c + 22*f5*d + 27*f4*e = 0
  eq10 : 14*f7*c + 19*f6*d + 24*f5*e = 0
  eq11 : 16*f7*d + 21*f6*e = 0

set_option maxHeartbeats 1300000 in
theorem Support.rowsSeven (h : Support 7 5 F G) :
    RowsSeven (F.coeff 6) (F.coeff 5) (F.coeff 4) (F.coeff 3) (F.coeff 2) (F.coeff 1) (F.coeff 0)
      (G.coeff 4) (G.coeff 3) (G.coeff 2) (G.coeff 1) (G.coeff 0) := by
  have hd := h.df
  have he := h.dg
  have hf : F.coeff 7 = 1 := by rw [← hd,coeff_natDegree,h.left.leadingCoeff]
  have hg : G.coeff 5 = 1 := by rw [← he,coeff_natDegree,h.right.leadingCoeff]
  have hf' (n) (hn : 7 < n) : F.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' (n) (hn : 5 < n) : G.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨_,hc⟩ := h.base
  constructor
  · have ht := form_coeff hc 11 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 10 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 9 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 8 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 7 (by decide)
    norm_num [Finset.sum_range_succ,hf,hg,hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 6 (by decide)
    norm_num [Finset.sum_range_succ,hg,hg'] at ht
    linear_combination ht
  · have ht := form_coeff hc 5 (by decide)
    norm_num [Finset.sum_range_succ,hg] at ht
    linear_combination ht
  · have ht := form_coeff hc 4 (by decide)
    norm_num [Finset.sum_range_succ] at ht
    linear_combination ht
  · have ht := form_coeff hc 3 (by decide)
    norm_num [Finset.sum_range_succ] at ht
    linear_combination ht
  · have ht := form_coeff hc 2 (by decide)
    norm_num [Finset.sum_range_succ] at ht
    linear_combination ht
  · have ht := form_coeff hc 1 (by decide)
    norm_num [Finset.sum_range_succ] at ht
    linear_combination ht


end J2.Fourteen392
