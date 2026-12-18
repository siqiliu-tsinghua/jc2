module

public import J2.Orbit360.CubicShape
public import J2.Orbit360.Specialize

/-! # The polynomial of the three inner sites -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Good

open ClockReduction IsLocalRing
open scoped Classical

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f : K[X]} {u S T M V : Finset K} {x y y' : K → O} {r t i j : K}
    {a d c b e : O} {w : K → ℤ} {q : ResidueField O}

variable {F G : K[X]} {z : K}

def tripleForm (F G : K[X]) :=
  -(F*G)+3*(X*derivative F*G)-2*(F*(X*derivative G))

theorem triple_coeff (h : tripleForm F G = C z) (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ Finset.range (n+1), (-(1:K)+3*i-2*↑(n-i:ℕ))*F.coeff i*G.coeff (n-i)) = 0 := by
  have hx (V : K[X]) (n : ℕ) : (X*derivative V).coeff n = n*V.coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,mul_comm]; simp
  have hc (V W : K[X]) : (V*W).coeff n =
      ∑ i ∈ Finset.range (n+1), V.coeff i*W.coeff (n-i) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => V.coeff i*W.coeff j)]
  have hh := congrArg (fun P : K[X] => P.coeff n) h
  change (tripleForm F G).coeff n = (C z).coeff n at hh
  rw [tripleForm,coeff_sub,coeff_add,coeff_neg,coeff_ofNat_mul,coeff_ofNat_mul,
    coeff_C,ite_eq_right hn.ne',hc F G,hc _ G,hc F _] at hh
  rw [← hh]
  simp only [hx,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

set_option maxHeartbeats 700000 in
theorem triple_system (h : tripleForm F G = C z) (hm : F.Monic) (hn : G.Monic)
    (hd : F.natDegree = 3) (he : G.natDegree = 4) :
    Coefficients (F.coeff 2) (F.coeff 1) (F.coeff 0) (G.coeff 3)
      (G.coeff 2) (G.coeff 1) (G.coeff 0) := by
  have hf : F.coeff 3 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hg : G.coeff 4 = 1 := by rw [← he,coeff_natDegree,hn.leadingCoeff]
  have hf' (n) (hn : 3 < n) : F.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' (n) (hn : 4 < n) : G.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  constructor
  · have ht := triple_coeff h 6 (by decide); norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := triple_coeff h 5 (by decide); norm_num [Finset.sum_range_succ,hf,hg,hf',hg'] at ht
    linear_combination ht
  · have ht := triple_coeff h 4 (by decide); norm_num [Finset.sum_range_succ,hf,hg,hf'] at ht
    linear_combination ht
  · have ht := triple_coeff h 3 (by decide); norm_num [Finset.sum_range_succ,hf] at ht
    linear_combination ht
  · have ht := triple_coeff h 2 (by decide); norm_num [Finset.sum_range_succ] at ht
    linear_combination ht
  have ht := triple_coeff h 1 (by decide); norm_num [Finset.sum_range_succ] at ht
  linear_combination ht

def cubic (K : Type*) [Field K] : K[X] := X^3+2*X^2+12*X+15

theorem triple_shape [CharP K 19] (h : tripleForm F G = C z) (hm : F.Monic) (hn : G.Monic)
    (hd : F.natDegree = 3) (he : G.natDegree = 4) (hf : F.coeff 0 ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ F.comp (C s*X) = C (s^3)*cubic K := by
  obtain ⟨s,hs,ha,hb,hc⟩ := (triple_system h hm hn hd he).solve hf
  have ht : F.coeff 3 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  refine ⟨s,hs,?_⟩
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow,hd]
  norm_num [Finset.sum_range_succ,ht,ha,hb,hc,cubic,add_comp,mul_comp,pow_comp,map_ofNat]
  ring

end J2.Orbit360
